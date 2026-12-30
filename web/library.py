#!/usr/bin/env python3
"""Pack the lessons and Maude's own library into library.json for the editor.

    library.py EXAMPLES MAUDE_LIBRARY OUT
"""
import json, os, sys

examples, lib, out = sys.argv[1:]
read = lambda *p: open(os.path.join(*p), encoding='utf-8').read()
groups = json.loads(read(examples, 'index.json'))
listed = {f for g in groups for f, _ in g['files']}
present = {f[:-6] for f in os.listdir(examples) if f.endswith('.maude')}
if listed != present:
    sys.exit(f'index.json and the files differ: {sorted(listed ^ present)}')
data = {
    'groups': [{'group': g['group'],
                'files': [{'name': f, 'title': t, 'text': read(examples, f + '.maude')} for f, t in g['files']]}
               for g in groups],
    'lib': {f: read(lib, f) for f in ('prelude.maude', 'model-checker.maude')},
}
with open(out, 'w', encoding='utf-8') as h:
    json.dump(data, h, ensure_ascii=False)
