# select.awk: the selection rule of tests/eval (README.md), applied to
# one mathcomp file.  Prints one line per selected lemma:
#   name<TAB>fact1 fact2 ...
# A lemma is selected when its proof is "Proof. S Qed." with S one of
#   rewrite ITEMS.   by rewrite ITEMS.   exact: ITEM.   by apply: ITEM.
# and every ITEM is "//" or [-][N][!|?][{occs}]X with X an identifier or
# a parenthesised application "(id args)" / "(@id args)" whose
# arguments contain none of [ ] / : (no pattern, no unfolding, no
# simplification /=).  The facts are the heads id, without repetition.
function trim(s) { gsub(/^[ \t]+|[ \t]+$/, "", s); return s }
function item_head(it,   h) {
  if (it == "//") return "";
  sub(/^-/, "", it); sub(/^[0-9]*[!?]/, "", it); sub(/^\{[0-9 ]+\}/, "", it);
  if (it ~ /^\(/) {
    if (it !~ /\)$/) return "!";
    if (it ~ /[][\/:]/ || it ~ /fun /) return "!";
    h = substr(it, 2); sub(/^@/, "", h); sub(/[ )].*$/, "", h);
  } else h = it;
  if (h !~ /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/) return "!";
  return h;
}
# split s at top-level spaces into arr; returns count, -1 if unbalanced
function split_items(s, arr,   n, d, i, c, cur) {
  n = 0; d = 0; cur = "";
  for (i = 1; i <= length(s); i++) {
    c = substr(s, i, 1);
    if (c == "(") d++;
    if (c == ")") d--;
    if (d < 0) return -1;
    if (c == " " && d == 0) { if (cur != "") arr[++n] = cur; cur = "" }
    else cur = cur c;
  }
  if (d != 0) return -1;
  if (cur != "") arr[++n] = cur;
  return n;
}
function judge(name, text,   p, q, scr, body, n, arr, i, h, facts, seen) {
  p = index(text, " Proof. ");
  if (p == 0) return;
  scr = substr(text, p + 8);
  q = index(scr, " Qed.");
  if (q == 0) return;
  scr = trim(substr(scr, 1, q - 1));
  if (scr ~ /^(by )?rewrite [^.]*\.$/ || scr ~ /^rewrite .*[^.]\.$/) {
    body = scr; sub(/^(by )?rewrite /, "", body); sub(/\.$/, "", body);
  } else if (scr ~ /^(exact: |by apply: )/) {
    body = scr; sub(/^(exact: |by apply: )/, "", body); sub(/\.$/, "", body);
    if (split_items(body, arr) != 1 && body !~ /^\(.*\)$/) return;
  } else return;
  if (body ~ /;/) return;
  n = split_items(body, arr);
  if (n <= 0) return;
  facts = ""; delete seen;
  for (i = 1; i <= n; i++) {
    h = item_head(arr[i]);
    if (h == "!") return;
    if (h != "" && !(h in seen)) { seen[h] = 1; facts = facts (facts == "" ? "" : " ") h }
  }
  printf "%s%s\t%s\n", mp, name, facts;
}
function modpath(   i, p) {
  p = ""; for (i = 1; i <= sp; i++) if (st[i] ~ /^M/) p = p substr(st[i], 2) ".";
  return p
}
# the module path (Module / Section / End), for the qualified name
{ nt = split($0, tk, /[ \t]+/);
  for (i = 1; i <= nt; i++) {
    if (tk[i] == "Module") { j = i + 1; if (tk[j] == "Import" || tk[j] == "Export") j++;
      if (tk[j] ~ /^[A-Za-z_][A-Za-z0-9_']*\.$/) { nm = tk[j]; sub(/\.$/, "", nm); st[++sp] = "M" nm } }
    else if (tk[i] == "Section" && tk[i+1] ~ /\.$/) st[++sp] = "S";
    else if (tk[i] == "End" && tk[i+1] ~ /^[A-Za-z_][A-Za-z0-9_']*\.$/ && sp > 0) sp--;
  } }
/^[ \t]*(Lemma|Theorem|Corollary|Fact|Remark)[ \t]/ {
  inb = 1; name = $2; sub(/[:(].*$/, "", name); mp = modpath(); text = "";
}
inb { text = text " " $0;
  if ($0 ~ /(Qed|Defined|Admitted|Abort)\./) { gsub(/[ \t]+/, " ", text); judge(name, text " "); inb = 0 } }
