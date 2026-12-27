"""YAML 1.2.2 production probes. A row tests a consequence in context,
not whether a particular derivation was used. No parser-generated oracles."""
from pathlib import Path
cases = []
def check(ids, yes, no):
    for i in ([ids] if isinstance(ids,int) else ids):
        cases.extend([(i,yes,True),(i,no,False)])

check(1,'a\x85b','a\x7fb')
check(2,'"\x7f"','"\x01"')
check(3,'\ufeffa','a\ufeffb')
for i,(a,b) in enumerate([
 ('- a','-\n@'),('? a\n: b','? @'),('x: y','x: @'),('[a,b]','[a,,b]'),
 ('[]','['),('[x]','[x'),('{}','{'),('{a}','{a'),('# x','# \x01'),
 ('&a x','& '),('[&a x,*a]','[* ]'),('! x','!<> x'),('|\n x','|0'),('>\n x','>0'),
 ("'a'","'a"),('"a"','"a'),('%a\n---','%a'),('a@','@'),('a`','`'),
 ('[a]','[,]'),('a\nb','a\n@\n---\n@'),('a\rb','@\rb'),('a\r\nb','@\r\nb'),
 ('a b','a\ufeffb'),('---\rx','---\r@'),('a: |2\r  a','a: |2\r @'),('#a\rx','#a\r@'),
 ('a: b','a: @'),('[a,\tb]','[a,\t@]'),('-\tx','-\t@'),('%a\n---','% \n---'),
 ('%YAML 1.2\n---','%YAML a.2\n---'),('"\\xAf"','"\\xGf"'),
 ('%TAG !a! !\n---','%TAG !é! !\n---'),('%TAG !a-9! !\n---','%TAG !a_! !\n---'),
 ('!<%20> x','!<%2> x'),('!a x','!a, x'),('"\\t"','"\\z"')],4):check(i,a,b)
for i,e in enumerate(list('0abtnvfre "/\\N_LP')+['x41','u0041','U00000041'],42):
    check(i,'"\\'+e+'"','"\\'+(e[:-1] if len(e)>1 else 'q')+'"')
check(45,'"\\\t"','"\\\v"')
check(62,'"\\n"','"\\X"')
check(63,'a:\n  b: c','a:\n\tb: c')
check([64,65,68,70,71],'a: |2\n \n  x','a: |2\n x')
check([66,67,69,72,73,74],'a: "x\n y"','a: "x\ny"')
for i in range(75,80): check(i,'#a\n#b\nx','#a\x01\nx')
check([80,81],'[a, # b\n b]','[a, # b\n ,b]')
for i,(a,b) in enumerate([
 ('%X','%'),('%X a','% X'),('%λ','%\t'),('%a x','%a \x01'),('%YAML 1.2','%YAML 1'),
 ('%YAML 1.2','%YAML 1.'),('%TAG ! !','%TAG ! '),('%TAG !h! !','%TAG !h !'),
 ('%TAG ! !','%TAG x !'),('%TAG !! !','%TAG !!! !'),('%TAG !a! !','%TAG !a!b! !'),
 ('%TAG ! !','%TAG !'),('%TAG ! !x','%TAG ! !%'),('%TAG ! x','%TAG ! ,')],82):
    check(i,a+'\n---',b+'\n---')
for i,(a,b) in enumerate([
 ('!a &b x','!a !b x'),('!!str x','!! x'),('!<x> y','!<> y'),('!a x','!% x'),
 ('! x','!! '),('&a x','& x\n&'),('&a: x','&[ x'),('&a x','& '),('[&a x,*a]','[*]'),
 ('a:','a: @'),('-','- @')],96):check(i,a,b)
for lo,q in [(107,'"'),(117,"'")]:
    for i in range(lo,117 if lo==107 else 126):
        body={107:'\t',108:'a',111:'a b',112:'a\\\n b',117:"''",118:'\t',119:'a',122:'a b'}.get(i,'a\n b')
        check(i,q+body+q,q+body)
for i,a in enumerate(['?x',':x','a,b','[a:b]','x#y','a b','a\tb','a b','a\n b','x\n y'],126):
    check(i,a,'@'+a)
for i,a in enumerate(['[[a]]','[]','[a,b,]','[a: b]','{}','{a,b,}','{a}','{? a : b}','{a: b}','{x: y}','{: b}','{x: y}','{"x":1}','{"x":1}','[x: y]','[? x : y]','[x: y]','["x":1]','[x : y]','["x" : y]','[a]','[{}]','["a"]','[!a b]','[!a []]','[!a]'],136):
    check(i,a,a[:-1])
check(162,'|2-\n  x','|22\n  x')
check(163,'|1\n x','|0\n x')
for i in range(164,183):
    style='|' if i<174 else '>'
    body=('+' if i in [168,169] else '-')+'\n a\n b\n\n  c\n  d\n e\n\n# end\n'
    check(i,style+body,style+'+'+body)
for i,a in enumerate(['- a\n- b','- a','- - x','- - x','x: y','x: y','? x\n: y','? x','? x\n: y','x: y','x: y','x: y','- x: y','a: b','x: [a]','x:\n - y','x: |\n y','x:\n y: z','x:\n- a'],183):
    check(i,a,a+'\n@')
for i,a in enumerate(['\ufeff# a\nx','--- x','x\n...','x\n... # a','---x','x','---','%a\n---','--- x','x\n...\n--- y'],202):
    check(i,a,'... x' if i in [204,205] else a+'\n---\n@')
# Exercise the entire C0 range and JSON-compatible boundary in both styles.
for q in ["'", '"']:
    for c in [*range(32), 32, 127, 133, 160, 0xfeff, 0x10000, 0x10ffff]:
        for prefix in ["", "x ", "λ"]:
            cases.append((107 if q == '"' else 118,q+prefix+chr(c)+q,c in (9,10,13) or c >= 32))
for nl in ["\n","\r","\r\n"]:
    for name in ["a","a-b","Z9"]:
        for tail in ["", " ", " x", " #comment"]:
            pre = "%TAG !"+name+"! !"+nl+"--- !"+name+"!"
            check(99,pre+"x"+tail,pre+tail)
for tail in [""," "," x"," #comment","\nx"]:
    check(99,"!!str"+tail,"!!"+tail)
check(100,"!", "!!")
for n in (1023, 1024, 1025):
    for i,key in [(154,"a"*n),(155,"\""+("a"*(n-2))+"\"")]:
        cases.append((i,"["+key+": b]",n<=1024))
        cases.append((193,key+": b",n<=1024))
assert {i for i,_,_ in cases}==set(range(1,212))
def write(rows):
    Path('probes.txt').write_text(''.join(f'{i} {int(ok)} '+ ' '.join(map(str,map(ord,s)))+'\n' for i,s,ok in rows))
if __name__=='__main__': write(cases)
