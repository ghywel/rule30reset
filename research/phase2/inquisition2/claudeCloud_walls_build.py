# claudeCloud_walls_build.py: builds walls-drawn.html from walls-drawn.src.html and walls-data.js (packed data).
import sys
src = open('walls-drawn.src.html').read()
data = open('walls-data.js').read().strip()
assert src.count('/*DATA*/') == 1
open('walls-drawn.html', 'w').write(src.replace('/*DATA*/', data))
