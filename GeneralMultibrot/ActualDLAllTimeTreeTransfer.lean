/-
Exact normalization of the all-time physical pruning across every
old absolute phase. The selected-p-step transfer alone is not
sufficient for the true f-invariant fat tree. This theorem uses
actual old-strip residue exclusion and the true noncritical tail
charts; every intermediate physical iterate is accounted for.
-/
module
public import GeneralMultibrot.ActualDLNestedSelectedStrips
public import GeneralMultibrot.ActualDLTreeHybridCorrespondence
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLTreeHybridCorrespondence GeneralMultibrot.ActualDLNestedSelectedStrips
namespace GeneralMultibrot.ActualDLAllTimeTreeTransfer
set_option maxHeartbeats 1900000

/-- A genuine old phase cannot enter a raw strip of another old
residue. This follows from actual remaining-image characteristic
sector and the true disjointness of all nonvalue phase images. -/
theorem actual_old_phase_strip_residue {d p:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (G:Level (n:=p) hd c y A B K)(i j:Fin p){z:ℂ}
    (hz:z∈(criticalIter d c)^[i.val] ''K)(hW:z∈G.W j):i=j:=by
  let f:=criticalIter d c
  obtain ⟨w,hw,rfl⟩:=hz
  have hMaps:=Level.maps_sector G j hW
  rw[←iterate_add_apply] at hMaps
  have hM:=iterate_mem_phase_mod G hw (p-j.val+i.val)
  have hmod:(p-j.val+i.val)%p=0:=by
    by_contra h
    exact disjoint_left.1 (G.nonvalue _ (Nat.pos_of_ne_zero h) (Nat.mod_lt _ G.pos)) hM hMaps
  have hpc:p-j.val+i.val<p+p:=by have h:=i.isLt;omega
  have hdiv:=Nat.mod_add_div (p-j.val+i.val) p
  rw[hmod,zero_add] at hdiv
  have hPos:0<p-j.val+i.val:=by have h:=j.isLt;omega
  have hdiv1:(p-j.val+i.val)/p=1:=by
    have h1:0<(p-j.val+i.val)/p:=by
      apply Nat.pos_of_ne_zero
      intro he
      rw[he,mul_zero] at hdiv
      exact (Nat.ne_of_gt hPos) hdiv.symm
    have h2:(p-j.val+i.val)/p<2:=by exact (Nat.div_lt_iff_lt_mul G.pos).2 (by omega)
    omega
  rw[hdiv1,mul_one] at hdiv
  apply Fin.ext;have h:=j.isLt;omega

/-- Exact chart expression after arbitrary k physical iterates. The
old return is applied floor((i+k)/p) times, never ceil/absolute p*k. -/
theorem actual_old_phase_chart_advance {d p:ℕ}(hp:0<p){c a:ℂ}{K L:Set ℂ}
    {J:ℂ→ℂ}(hInv:MapsTo ((criticalIter d c)^[p]) L L)
    (hConj:∀z∈L,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hTail:∀i:Fin p,MapsTo ((criticalIter d c)^[p-1-i.val]) ((criticalIter d c)^[i.val] ''K) L)
    (i:Fin p){z:ℂ}(hz:z∈(criticalIter d c)^[i.val] ''K)(k:ℕ):
    J ((criticalIter d c)^[p-1-(i.val+k)%p] ((criticalIter d c)^[k] z))=
      (criticalIter d a)^[(i.val+k)/p] (J ((criticalIter d c)^[p-1-i.val] z)):=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let r:ℕ:=(i.val+k)%p
  let m:ℕ:=(i.val+k)/p
  have hr:r<p:=Nat.mod_lt _ hp
  have hdiv:r+p*m=i.val+k:=Nat.mod_add_div _ _
  have hAr:p-1-r+k=p*m+(p-1-i.val):=by have h:=i.isLt;omega
  have hJ(m:ℕ)(w:ℂ)(hw:w∈L):J (F^[m] w)=g^[m] (J w):=by
    induction m with
    | zero=>rfl
    | succ m ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hInv.iterate m) hw),ih]
  change J (f^[p-1-r] (f^[k] z))=g^[m] (J (f^[p-1-i.val] z))
  rw[←iterate_add_apply,hAr,iterate_add_apply,iterate_mul]
  exact hJ m _ (hTail i hz)

/-- Global f-invariant tree slice vs relative model tree. All
physical intermediate iterates give exactly the model checks;
conversely all model checks occur among physical multiples p. -/
theorem actual_global_tree_slice_transfer {d p q:ℕ}{hd:2≤d}{c a y x y':ℂ}{A B C D P Q:ℝ}
    {Kold K Kmod E E':Set ℂ}(hp:0<p)
    (O:Level (n:=p) hd c x A B Kold)
    (G:Level (n:=p*q) hd c y C D K)
    (N:Level (n:=q) hd a y' P Q Kmod)
    {J:ℂ→ℂ}{L:Set ℂ}
    (hInv:MapsTo ((criticalIter d c)^[p]) L L)
    (hConj:∀z∈L,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hTail:∀i:Fin p,MapsTo ((criticalIter d c)^[p-1-i.val]) ((criticalIter d c)^[i.val] ''Kold) L)
    (hE:∀i:Fin p,(criticalIter d c)^[i.val] ''Kold⊆E)
    (hJ:∀i:Fin p,InjOn (J∘((criticalIter d c)^[p-1-i.val])) ((criticalIter d c)^[i.val] ''Kold))
    (hImage:∀i:Fin p,(J∘((criticalIter d c)^[p-1-i.val])) '' ((criticalIter d c)^[i.val] ''Kold)=E')
    (hNest:∀j:Fin (p*q),G.W j⊆O.W ⟨j.val%p,Nat.mod_lt _ hp⟩)
    (hBad:∀i:Fin p,∀l:Fin q,∀z∈((criticalIter d c)^[i.val] ''Kold),
      z∈G.W (absPhase hp i.isLt l)\((criticalIter d c)^[(absPhase hp i.isLt l).val] ''K)↔
      J ((criticalIter d c)^[p-1-i.val] z)∈N.W l\((criticalIter d a)^[l.val] ''Kmod))
    (i:Fin p):
    (J∘((criticalIter d c)^[p-1-i.val])) '' (Tree G 1 0 E∩((criticalIter d c)^[i.val] ''Kold))=Tree N 1 0 E':=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let M:ℂ→ℂ:=J∘(f^[p-1-i.val])
  let C₀:Fin p→Set ℂ:=fun i=>f^[i.val] ''Kold
  have hMap(k:ℕ){z:ℂ}(hz:z∈C₀ i):f^[k] z∈C₀ ⟨(i.val+k)%p,Nat.mod_lt _ hp⟩:=by
    obtain ⟨w,hw,rfl⟩:=hz
    rw[←iterate_add_apply,Nat.add_comm k i.val]
    exact iterate_mem_phase_mod O hw _
  have hMem(z:ℂ)(hz:z∈C₀ i):z∈Tree G 1 0 E↔M z∈Tree N 1 0 E':=by
    constructor
    · intro ht
      refine ⟨hImage i ▸ mem_image_of_mem _ hz,?_⟩
      intro k l _ hbad
      simp only[Nat.mul_one] at hbad
      let j:=absPhase hp i.isLt l
      have hm:(i.val+k*p)%p=i.val:=by simp[Nat.mod_eq_of_lt i.isLt]
      have hdv:(i.val+k*p)/p=k:=by rw[Nat.mul_comm k p,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,zero_add]
      have hz0:f^[k*p] z∈C₀ i:=by simpa only[hm,Fin.eta] using hMap (k*p) hz
      have he:=actual_old_phase_chart_advance hp hInv hConj hTail i hz (k*p)
      rw[hm,hdv] at he
      have hbad':f^[k*p] z∈G.W j\(f^[j.val] ''K):=(hBad i l _ hz0).2 (he.symm ▸ hbad)
      exact ht.2 (k*p) j (by rw[Nat.mod_one,Nat.mod_one]) (by simpa only[Nat.mul_one] using hbad')
    · intro ht
      refine ⟨hE i hz,?_⟩
      intro k j _ hBadF
      simp only[Nat.mul_one] at hBadF
      let r:Fin p:=⟨(i.val+k)%p,Nat.mod_lt _ hp⟩
      have hzR:f^[k] z∈C₀ r:=hMap k hz
      have hrEq:r=(⟨j.val%p,Nat.mod_lt _ hp⟩:Fin p):=actual_old_phase_strip_residue O r _ hzR (hNest j hBadF.1)
      have hMod:j.val%p=r.val:=congrArg Fin.val hrEq.symm
      obtain ⟨l,hl⟩:=actual_relative_phase_indices hp r.isLt j hMod
      have hJidx:absPhase hp r.isLt l=j:=Fin.ext hl.symm
      rw[←hJidx] at hBadF
      have hbad':J (f^[p-1-r.val] (f^[k] z))∈N.W l\(g^[l.val] ''Kmod):=(hBad r l _ hzR).1 hBadF
      have he:=actual_old_phase_chart_advance hp hInv hConj hTail i hz k
      change J (f^[p-1-r.val] (f^[k] z))=g^[(i.val+k)/p] (M z) at he
      rw[he] at hbad'
      exact ht.2 ((i.val+k)/p) l (by rw[Nat.mod_one,Nat.mod_one]) (by simpa only[Nat.mul_one] using hbad')
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩;exact (hMem z hz.2).1 hz.1
  · intro hw
    obtain ⟨z,hz,hEq⟩:=hImage i |>.symm ▸ hw.1
    have he:M z=w:=hEq
    exact ⟨z,⟨(hMem z hz).2 (he.symm ▸ hw),hz⟩,hEq⟩

end GeneralMultibrot.ActualDLAllTimeTreeTransfer
