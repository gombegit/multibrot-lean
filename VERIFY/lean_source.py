import re
# Lean line/block comments, including nested block comments, and double-quoted strings.
# A source lint for the conventions in this project, not a Lean parser.
token = re.compile(r'/\-|\-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
def strip(t):
    out=[]
    start=0
    i=0
    while True:
        m=token.search(t,i)
        if not m: break
        out.append(t[start:m.start()])
        i=m.end()
        if m[0]=='/-':
            depth=1
            while depth:
                end=blocks.search(t,i)
                if not end: raise ValueError("unclosed comment")
                i=end.end()
                depth += (1 if end[0]=='/-' else -1)
        out.append(" ")
        start=i
    return "".join(out)+t[start:]
blocks=re.compile(r'/-|-/')

# Match ordinary named declarations in these sources. A match is evidence
# of an expected name only. Macro-generated declarations are out of scope.
declaration = re.compile(
    r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)?(?:(?:public|protected|noncomputable|private|partial|unsafe)[ \t]+)*"
    r"(?:lemma|theorem|def|structure|inductive|abbrev)[ \t]+([\w.']+)(?=[ \t\n:({\[])",
    re.MULTILINE,
)

def declared_names(text):
    return sorted({s.split('.')[-1] for s in declaration.findall(strip(text)) if not s.endswith('.')})
