"""Build an offline viewer from the reproducible census, keeping large outputs local."""
import base64
import hashlib
from pathlib import Path
import shutil
import sys

p=Path(__file__).resolve().parent
source=Path(sys.argv[1])
raw=(source/'counts.bin').read_bytes()
if hashlib.sha256(raw).hexdigest()!='03450dd4ea230197afe1c80dc1f01264cf173a815c820dd3761e7b7fcd4f0e46':
    raise ValueError('unexpected count digest')
# Population, survivors and twin pairs each fit in 24 bits.
data=bytearray(len(raw)//16*9)
for i,j in enumerate([0,1,2,4,5,6,12,13,14]):
    data[i::9]=raw[j::16]
html=(p/'template.html').read_text().replace('CENSUS_DATA_HERE',base64.b64encode(data).decode('ascii'))
shutil.copyfile(source/'rule30-population.csv.gz',p/'rule30-population.csv.gz')
(p/'index.html').write_text(html)
