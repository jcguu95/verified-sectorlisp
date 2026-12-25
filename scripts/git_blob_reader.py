"""Read committed Git blobs over one batch process; never inspect worktree data."""
import atexit
import subprocess

class GitBlobReader:
    def __init__(self, root):
        self.root = root
        self.process = None
        self.blobs = {}
        atexit.register(self.close)

    def read_optional(self, head, path):
        key = (head, path)
        if key in self.blobs:
            return self.blobs[key]
        if self.process is None:
            self.process = subprocess.Popen(['git', 'cat-file', '--batch'], cwd=self.root,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        query = head + ':' + path
        assert '\n' not in query
        self.process.stdin.write((query + '\n').encode())
        self.process.stdin.flush()
        header = self.process.stdout.readline().split()
        if header == [query.encode(), b'missing']:
            self.blobs[key] = None
            return None
        assert len(header) == 3 and header[1] == b'blob', (query, header)
        count = int(header[2])
        data = self.process.stdout.read(count)
        assert len(data) == count and self.process.stdout.read(1) == b'\n', query
        self.blobs[key] = data
        return data

    def read(self, head, path):
        data = self.read_optional(head, path)
        assert data is not None, (head, path)
        return data

    def read_verification_input(self, head, name):
        """Read current metadata locations, falling back to historical commits."""
        assert name in {'compute-inputs.json', 'source-pins.sha256',
                        'source-and-imports.sha256'}, name
        data = self.read_optional(head, 'verification/' + name)
        return self.read(head, name) if data is None else data

    def close(self):
        if self.process is not None:
            self.process.stdin.close()
            self.process.wait()
            self.process.stdout.close()
            self.process = None
