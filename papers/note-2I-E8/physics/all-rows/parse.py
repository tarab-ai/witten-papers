import re,html,pickle,subprocess,pathlib
PDF=pathlib.Path(__file__).resolve().parents[4]/'sources/literature/bridge1223/1811.04921/p.pdf'
pages=subprocess.run(['pdftotext','-bbox','-f','59','-l','73',str(PDF),'-'],capture_output=True,text=True,check=True).stdout.split('<page ')[1:]
items=[]; 
for pn,p in enumerate(pages):
    for m in re.finditer(r'<word xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" yMax="([\d.]+)">(.*?)</word>',p):
        x0,y0,x1,y1=map(float,m.groups()[:4]); items.append((pn+59,(y0+y1)/2,x0,x1,html.unescape(m.group(5)),y1-y0))
if __name__=='__main__':
    import sys
    for pg in range(59,74):
        rows={}
        for it in items:
            if it[0]==pg: rows.setdefault(round(it[1]),[]).append(it)
        print('== page',pg)
        for y in sorted(rows): print(y,' '.join(f'{w[4]}@{(w[2]+w[3])/2:.0f}' for w in sorted(rows[y],key=lambda w:w[2])))
