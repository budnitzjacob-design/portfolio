from pathlib import Path
from zipfile import ZipFile
import subprocess,hashlib,shutil,json,copy,re
sha=lambda b:hashlib.sha256(b).hexdigest()
for f in sorted(Path('_reading').glob('*.tex')):
 k=f.stem
 pdf=Path('manuscripts',k+'.pdf')
 src=Path('manuscripts/sources',k+'.zip')
 old={str(p):sha(p.read_bytes()) for p in [pdf,src]}
 for _ in range(2):
  proc=subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',f.name],cwd=f.parent,stdout=subprocess.PIPE)
  if proc.returncode:print(proc.stdout.decode(errors='replace')[-900:]);proc.check_returncode()
 log=f.with_suffix('.log').read_text(errors='replace')
 print(k, re.findall(r'(?:Overfull|undefined|Missing character).*',log))
 assert not re.search(r'undefined|Missing character',log)
 output=f.with_suffix('.pdf')
 text=subprocess.check_output(['pdftotext','-layout',output,'-']).decode()
 print('pages',list(map(lambda x:len(x.split()),text.split('\f')[:-1])),text[:160])
 assert '??' not in text and 'December 27, 2026' in text and 'Abstract:' in text
 assert not [v for v in re.findall(r'Overfull \\hbox \(([0-9.]+)pt',log) if float(v)>4]
 shutil.copyfile(output,pdf)
 with ZipFile(src) as z:
  files={n:z.read(n) for n in z.namelist()}
  names=list(files)
  changes={n:f.read_bytes() for n in names if n.endswith('.tex') and b'documentclass' in files[n]}
  assert len(changes)==1
  for n in names:
   if n.endswith('.pdf'):changes[n]=pdf.read_bytes()
  for n in names:
   if 'manifest' in n.lower() or 'sha256' in n.lower():
    b=files[n]
    for name,v in list(changes.items()):b=b.replace(sha(files[name]).encode(),sha(v).encode())
    if b!=files[n]:changes[n]=b
  with ZipFile(f.with_suffix('.zip'),'w') as w:
   for item in z.infolist():w.writestr(copy.copy(item),changes.get(item.filename,files[item.filename]))
 shutil.copyfile(f.with_suffix('.zip'),src)
 with ZipFile(src) as z:
  assert z.namelist()==names
  for n,b in files.items():
   if n.endswith('.lean') or n not in changes:assert z.read(n)==b
 print('HASH',json.dumps([k,old,{str(p):sha(p.read_bytes()) for p in [pdf,src]},text.count('\f')]))
