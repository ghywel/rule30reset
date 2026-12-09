#!/usr/bin/env python3
"""test_registry_reads.py: the container's config.php reads the token registry only when a request could need it.

COMMAND:  python3 tools/store/docker/test_registry_reads.py      (needs the php command line; no Docker, nothing leaves
this machine)

It serves store.php with docker/config.php under PHP's built-in server, through registry_reads_router.php, which logs
every open and stat of workers.json. A request with no token (the image's health check, every 30 seconds, or a
stranger's probe) must be answered as before without touching the registry. Every request that carries a token must
still read it afresh, so that adding or revoking a token takes effect at once. Every check prints PASS or FAIL, and
the script exits non-zero if any fails.
"""
import hashlib
import http.client
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
RESULTS = []
A, B = 'alice-token-' + 'a' * 20, 'bob-token-' + 'b' * 20


def check(name, ok, detail=''):
    RESULTS.append(ok)
    print('%s  %s%s' % ('PASS' if ok else 'FAIL', name, ('  (' + str(detail) + ')') if detail and not ok else ''))


def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()


def save_registry(path, workers):
    """Replace the registry in one step, as store-admin does."""
    tmp = path.with_name(path.name + '.tmp')
    tmp.write_text(json.dumps(workers))
    os.replace(tmp, path)


def serve(tmp, port, registry, touches, https_only):
    env = dict(os.environ, SHAREDSTORE_CONFIG=str(HERE / 'config.php'), STORE_PHP=str(HERE.parent / 'store.php'),
               STORE_WORKERS_FILE='counted://' + str(registry), REGISTRY_TOUCHES=str(touches),
               STORE_DATA_DIR=str(tmp / 'data'), STORE_LOG_FILE=str(tmp / 'store.log'),
               STORE_REQUIRE_HTTPS='true' if https_only else 'false')
    p = subprocess.Popen(['php', '-S', '127.0.0.1:%d' % port, '-t', str(tmp / 'root'),
                          str(HERE / 'registry_reads_router.php')],
                         env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(50):
        try:
            c = http.client.HTTPConnection('127.0.0.1', port, timeout=2)
            c.request('GET', '/')
            c.getresponse().read()
            return p
        except OSError:
            time.sleep(0.1)
    p.terminate()
    raise RuntimeError('php server did not start')


def call(port, query='whoami', headers=None):
    c = http.client.HTTPConnection('127.0.0.1', port, timeout=10)
    c.request('GET', '/store.php?' + query, headers=headers or {})
    r = c.getresponse()
    body = r.read()
    try:
        return r.status, json.loads(body)
    except ValueError:
        return r.status, body


def touched(touches):
    """(opens, stats) of the registry since the last call, and start counting afresh."""
    lines = touches.read_text().split() if touches.exists() else []
    touches.write_text('')
    return lines.count('open'), lines.count('stat')


def main():
    if not shutil.which('php'):
        print('php not found')
        return 2
    tmp = pathlib.Path(tempfile.mkdtemp(prefix='store-registry-test-'))
    servers = []
    try:
        for d in ('data', 'root', 'config'):
            (tmp / d).mkdir()
        registry, touches = tmp / 'config' / 'workers.json', tmp / 'touches'
        save_registry(registry, {'alice': sha(A), 'bob': sha(B)})
        servers.append(serve(tmp, 8781, registry, touches, https_only=False))
        servers.append(serve(tmp, 8782, registry, touches, https_only=True))
        touched(touches)

        got = [call(8781) for _ in range(5)]
        check('a request with no token is refused as before (401, token required)',
              all(s == 401 and d == {'error': 'token required'} for s, d in got), got[0])
        check('... and the registry is neither opened nor even looked at', touched(touches) == (0, 0))

        s, d = call(8782)
        check('over plain HTTP where HTTPS is required, no token: refused as before (403)',
              s == 403 and d == {'error': 'HTTPS required'}, (s, d))
        check('... without touching the registry', touched(touches) == (0, 0))

        s, d = call(8781, headers={'X-Store-Token': A})
        check('a request with a token is answered from the registry', s == 200 and d == {'worker': 'alice'}, (s, d))
        check('... which it opened once, for that request', touched(touches)[0] == 1)

        got = [call(8781, headers={'X-Store-Token': B}) for _ in range(3)]
        check('each request with a token reads the registry afresh (3 requests, 3 reads)',
              all(x == (200, {'worker': 'bob'}) for x in got) and touched(touches)[0] == 3, got)

        s, d = call(8781, headers={'Authorization': 'Bearer ' + A})
        check('a token sent as "Authorization: Bearer" is still found', s == 200 and d == {'worker': 'alice'}, (s, d))
        check('... after reading the registry', touched(touches)[0] == 1)

        s, d = call(8781, headers={'Authorization': 'Basic eDp5'})
        check('any other Authorization header still has the registry read, and is refused as before',
              s == 401 and d == {'error': 'token required'} and touched(touches)[0] == 1, (s, d))

        s, d = call(8781, headers={'X-Store-Token': 'not-a-token'})
        check('an unknown token is refused as before', s == 401 and d == {'error': 'unknown token'}, (s, d))
        touched(touches)

        save_registry(registry, {'bob': sha(B)})
        s, d = call(8781, headers={'X-Store-Token': A})
        s2, d2 = call(8781, headers={'X-Store-Token': B})
        check('a revoked token is refused on the very next request, with no restart',
              s == 401 and d == {'error': 'unknown token'} and (s2, d2) == (200, {'worker': 'bob'}), (s, d, s2, d2))

        save_registry(registry, {'bob': sha(B), 'alice': sha(A)})
        s, d = call(8781, headers={'X-Store-Token': A})
        check('a token added back works on the very next request', (s, d) == (200, {'worker': 'alice'}), (s, d))

        registry.write_text('{not json')
        s, d = call(8781, headers={'X-Store-Token': B})
        check('a damaged registry still names no worker', s == 401 and d == {'error': 'unknown token'}, (s, d))
        save_registry(registry, {'bob': sha(B), 'alice': sha(A)})

        env = dict(os.environ, SHAREDSTORE_CONFIG=str(HERE / 'config.php'), STORE_WORKERS_FILE=str(registry),
                   STORE_DATA_DIR=str(tmp / 'data'), STORE_LOG_FILE=str(tmp / 'store.log'))
        r = subprocess.run(['php', str(HERE / 'store-admin'), 'check'], env=env, capture_output=True, text=True)
        try:
            shown = json.loads(r.stdout)
        except ValueError:
            shown = {}
        check('on the command line (store-admin check) the registry is always read',
              r.returncode == 0 and sorted(shown.get('workers', [])) == ['alice', 'bob'] and shown.get('registry_state') == 'ok',
              r.stderr.strip() or r.stdout.strip())
    finally:
        for p in servers:
            p.terminate()
            p.wait()
        shutil.rmtree(tmp, ignore_errors=True)
    print('\n%d of %d checks pass' % (sum(RESULTS), len(RESULTS)))
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.exit(main())
