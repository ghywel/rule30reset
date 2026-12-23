"""Install an isolated working copy and manage the current user's login-session job."""
from pathlib import Path
import os
import sys
import plistlib
import subprocess
import shutil

LABEL='local.rule30.accumulated'
DOMAIN='gui/'+str(os.getuid())
SERVICE=DOMAIN+'/'+LABEL
HERE=Path(__file__).resolve().parent
ROOT=Path.home()/'np-scratch-int'/'rule30tools'/'population'/'accumulated'
PLIST=ROOT/(LABEL+'.plist')
PAUSE=ROOT/'PAUSE'

def loaded():
    return subprocess.run(['/bin/launchctl','print',SERVICE],
                          stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0

def install():
    if loaded(): raise SystemExit('Stop the loaded job before replacing its files.')
    ROOT.mkdir(parents=True,exist_ok=True)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-pthread','-mcpu=native',
                    str(HERE/'scan.cpp'),'-o',str(ROOT/'scan.new')],check=True)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-fobjc-arc',
                    '-framework','Foundation','-framework','Metal',str(HERE/'metal.mm'),
                    '-o',str(ROOT/'scan-metal.new')],check=True)
    (ROOT/'scan.new').replace(ROOT/'scan')
    (ROOT/'scan-metal.new').replace(ROOT/'scan-metal')
    for name in ['watch.py','control.py','dashboard.py','projection.py','projection.html']:
        if (ROOT/name).resolve()!=(HERE/name).resolve():
            shutil.copyfile(HERE/name,ROOT/name)
    curve = HERE.parent / 'thirds' / 'curve.csv'
    if HERE != ROOT:
        shutil.copyfile(curve,ROOT/'curve.csv')
    for name,cmd in [('Start or resume','start'),('Pause','pause'),('Stop','stop')]:
        f=ROOT/(name+'.command')
        f.write_text('#!/bin/bash\ncd "$(dirname "$0")" || exit 1\nexec /usr/bin/python3 -B control.py '+cmd+'\n')
        f.chmod(0o755)
    PLIST.write_bytes(plistlib.dumps(dict(Label=LABEL,RunAtLoad=True,
        ProgramArguments=['/usr/bin/python3','-B',str(ROOT/'watch.py'),'run'],
        WorkingDirectory=str(ROOT),ProcessType='Standard',
        StandardErrorPath=str(ROOT/'errors.log'),StandardOutPath=str(ROOT/'worker.log'),
        ExitTimeOut=45)))
    print('Installed in',ROOT)

def main(cmd):
    if cmd=='install':install()
    elif cmd=='start':
        PAUSE.unlink(missing_ok=True)
        if not loaded():
            subprocess.run(['/bin/launchctl','bootstrap',DOMAIN,str(PLIST)],check=True)
        else:
            subprocess.run(['/bin/launchctl','kickstart',SERVICE],check=True)
        print('Search enabled. Check index.html in',ROOT)
    elif cmd=='pause':
        PAUSE.touch()
        print('Pause requested. The last complete checkpoint is retained.')
    elif cmd=='stop':
        if loaded():subprocess.run(['/bin/launchctl','bootout',SERVICE],check=True)
        print('Job unloaded. The last complete checkpoint is retained.')
    elif cmd=='status':
        print('Loaded' if loaded() else 'Unloaded')
        if (ROOT/'status.json').exists():print((ROOT/'status.json').read_text())
    else: raise SystemExit('install | start | pause | stop | status')

if __name__=='__main__':main(sys.argv[1])
