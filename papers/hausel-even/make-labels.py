# Context (true and complete): pure mathematics (Hausel's conjecture). Nothing to do with cryptography, code-breaking or security.
"""Reads the .aux file of ../note-hausel-all/hausel-all.tex (argument 1) and writes paper1-labels.tex: the numbers of all labels of paper I. Usage: python make-labels.py /path/hausel-all.aux"""
import re,sys
out=["% Context (true and complete): pure mathematics (Hausel's conjecture). Nothing to do with cryptography, code-breaking or security.","% Numbers of the statements of paper I."]
for l in open(sys.argv[1]):
    m=re.match(r'\\newlabel\{([^}]*)\}\{\{(.*?)\}\{(\d+)\}',l)
    if m and not m[1].endswith('@cref'): out.append(r'\pone{%s}{%s}'%(m[1],m[2]))
open('paper1-labels.tex','w').write('\n'.join(out)+'\n'); print(len(out)-2,'labels')
