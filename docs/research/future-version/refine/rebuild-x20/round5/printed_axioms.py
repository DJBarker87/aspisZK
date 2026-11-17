"""Parse #print axioms displays into constant Names, retaining display tokens.
Universe applications are syntax on a constant occurrence, not part of its Name.
No abbreviation resolution or standard-axiom renaming is performed.
"""
def parse(text):
 tokens=[];start=0;depth=0;quoted=0
 for i,c in enumerate(text):
  if c=='«':quoted+=1
  elif c=='»':quoted-=1
  elif not quoted:
   if c=='{':depth+=1
   elif c=='}':depth-=1
   elif c==',' and depth==0:tokens.append(text[start:i].strip());start=i+1
  assert depth>=0 and quoted>=0
 assert depth==0 and quoted==0
 tokens.append(text[start:].strip());result=[]
 for token in tokens:
  if not token:continue
  name=token;quoted=0;split=None
  for i,c in enumerate(token):
   if c=='«':quoted+=1
   elif c=='»':quoted-=1
   elif not quoted and token.startswith('.{',i):split=i;break
  if split is not None:
   assert token.endswith('}'),token
   name=token[:split]
   assert '{' not in name and '}' not in name,token
  assert name and not any(c.isspace() for c in name),token
  result.append(dict(display=token,name=name,universe_application_removed=split is not None))
 return result
