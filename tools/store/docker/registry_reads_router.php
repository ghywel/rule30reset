<?php
/*
 * Router for test_registry_reads.py only: serves store.php under PHP's built-in server with the container's
 * config.php, and makes every touch of the token registry visible. The registry path given to the store is
 * counted:///real/path; this wrapper passes each open and stat through to the real file and logs one line for it
 * ("open" or "stat") to the file named by REGISTRY_TOUCHES. Not part of the image.
 */
final class CountedFile
{
    public $context;
    private $handle;

    private static function note(string $what): void
    {
        file_put_contents(getenv('REGISTRY_TOUCHES'), "$what\n", FILE_APPEND | LOCK_EX);
    }

    private static function real(string $path): string
    {
        return substr($path, strlen('counted://'));
    }

    public function stream_open(string $path, string $mode, int $options, ?string &$opened): bool
    {
        self::note('open');
        $this->handle = @fopen(self::real($path), $mode);
        return $this->handle !== false;
    }

    public function stream_read(int $count): string|false
    {
        return fread($this->handle, $count);
    }

    public function stream_eof(): bool
    {
        return feof($this->handle);
    }

    public function stream_stat(): array|false
    {
        return fstat($this->handle);
    }

    public function stream_close(): void
    {
        fclose($this->handle);
    }

    public function url_stat(string $path, int $flags): array|false
    {
        self::note('stat');
        $real = self::real($path);
        $link = ($flags & STREAM_URL_STAT_LINK) !== 0;
        return ($flags & STREAM_URL_STAT_QUIET) ? @($link ? lstat($real) : stat($real)) : ($link ? lstat($real) : stat($real));
    }
}

stream_wrapper_register('counted', CountedFile::class);
if (parse_url($_SERVER['REQUEST_URI'] ?? '', PHP_URL_PATH) !== '/store.php') {
    http_response_code(404);
    exit;
}
require getenv('STORE_PHP');
