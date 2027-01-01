/-
Exact pruning transfer under the actual normalized old hybrid chart.
The selected physical strip phases are all residues of one fixed
old period. Each membership is transported by actual physical
marked rays; no symbolic sector membership substitution occurs.
-/
module
public import GeneralMultibrot.ActualDLActualTree
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
namespace GeneralMultibrot.ActualDLTreeHybridCorrespondence
set_option maxHeartbeats 1200000

/-- Complete relative phase index: every absolute phase of residue i
has a unique index in the actual q-cycle. -/
theorem actual_relative_phase_indices {p q i:ℕ}(hp:0<p)(hi:i<p)
    (j:Fin (p*q))(hj:j.val%p=i):
    ∃l:Fin q,j.val=l.val*p+i:=by
  let l:=j.val/p
  have hl:l<q:=by
    dsimp[l]
    apply (Nat.div_lt_iff_lt_mul hp).2
    simpa only[Nat.mul_comm q p] using j.isLt
  refine ⟨⟨l,hl⟩,?_⟩
  have h:=Nat.mod_add_div j.val p
  rw[hj,Nat.mul_comm p] at h
  change j.val=l*p+i
  dsimp[l]
  omega

def absPhase {p q i:ℕ}(hp:0<p)(hi:i<p)(l:Fin q):Fin (p*q):=
  ⟨l.val*p+i,by
    calc
      l.val*p+i<l.val*p+p:=Nat.add_lt_add_left hi _
      _=(l.val+1)*p:=by rw[Nat.add_mul,one_mul]
      _≤p*q:=by rw[Nat.mul_comm p q];exact Nat.mul_le_mul_right p l.isLt⟩

/-- The literal pruning subsets commute exactly with true hybrid
conjugacy, given the verified physical-to-model marked-strip
membership and corresponding phase images.
The absolute and relative iteration times are not conflated. -/
theorem actual_DL_tree_transfer {d p q i:ℕ}{hd:2≤d}{c a y y':ℂ}{A B C D:ℝ}{K K' E E':Set ℂ}
    (hp:0<p)(hi:i<p)
    (G:Level (n:=p*q) hd c y A B K)(N:Level (n:=q) hd a y' C D K')
    {J:ℂ→ℂ}(hJ:InjOn J E)(hImage:J ''E=E')
    (hEInv:MapsTo ((criticalIter d c)^[p]) E E)
    (hConj:∀z∈E,J (((criticalIter d c)^[p]) z)=criticalIter d a (J z))
    (hW:∀l:Fin q,∀z∈E,z∈G.W (absPhase hp hi l)↔J z∈N.W l)
    (hK:∀l:Fin q,
      J '' (E∩((criticalIter d c)^[(absPhase hp hi l).val] '' K))=
        E'∩((criticalIter d a)^[l.val] ''K')):
    J ''Tree G p i E=Tree N 1 0 E':=by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  have hJIter(k:ℕ)(z:ℂ)(hz:z∈E):J (F^[k] z)=g^[k] (J z):=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hEInv.iterate k) hz),ih]
  have hKmem(l:Fin q)(z:ℂ)(hz:z∈E):
      z∈f^[(absPhase hp hi l).val] ''K↔J z∈g^[l.val] ''K':=by
    constructor
    · intro h
      have hM:J z∈J ''(E∩(f^[(absPhase hp hi l).val] ''K)):=mem_image_of_mem _ ⟨hz,h⟩
      have hM':J z∈E'∩(g^[l.val] ''K'):=hK l ▸ hM
      exact hM'.2
    · intro h
      have h':J z∈J '' (E∩(f^[(absPhase hp hi l).val] ''K)):=by
        rw[hK];exact ⟨hImage ▸ mem_image_of_mem J hz,h⟩
      obtain ⟨w,hw,he⟩:=h'
      exact (hJ hw.1 hz he) ▸ hw.2
  have hBad(l:Fin q)(z:ℂ)(hz:z∈E):
      z∈G.W (absPhase hp hi l)\(f^[(absPhase hp hi l).val] ''K)↔J z∈N.W l\(g^[l.val] ''K'):=by
    simp only[mem_diff,hW l z hz,hKmem l z hz]
  have hMem(z:ℂ)(hz:z∈E):z∈Tree G p i E↔J z∈Tree N 1 0 E':=by
    constructor
    · intro ht
      refine ⟨hImage ▸ mem_image_of_mem _ hz,?_⟩
      intro k l hl hT
      simp only[Nat.mul_one] at hT
      have hMod:(absPhase hp hi l).val%p=i%p:=by
        change (l.val*p+i)%p=i%p
        simp
      have hBadF:F^[k] z∈G.W (absPhase hp hi l)\(f^[(absPhase hp hi l).val] ''K):=
        (hBad l _ ((hEInv.iterate k) hz)).2 (by rw[hJIter k z hz];exact hT)
      have hIter:F^[k] z=f^[k*p] z:=by rw[←iterate_mul,Nat.mul_comm p k]
      exact ht.2 k (absPhase hp hi l) hMod (hIter ▸ hBadF)
    · intro ht
      change z∈E∧∀k:ℕ,∀j:Fin (p*q),j.val%p=i%p→f^[k*p] z∉G.W j\(f^[j.val] ''K)
      refine ⟨hz,?_⟩
      intro k j hj hBadF
      rw[Nat.mod_eq_of_lt hi] at hj
      obtain ⟨l,hl⟩:=actual_relative_phase_indices hp hi j hj
      have he:absPhase hp hi l=j:=Fin.ext hl.symm
      rw[←he] at hBadF
      have hIter:f^[k*p] z=F^[k] z:=by rw[Nat.mul_comm k p,iterate_mul]
      have hBF:F^[k] z∈G.W (absPhase hp hi l)\(f^[(absPhase hp hi l).val] ''K):=hIter ▸ hBadF
      have hB: J (F^[k] z)∈N.W l\(g^[l.val] ''K'):=(hBad l _ ((hEInv.iterate k) hz)).1 hBF
      rw[hJIter k z hz] at hB
      exact ht.2 k l (by rw[Nat.mod_one,Nat.mod_one]) (by simpa only[Nat.mul_one] using hB)
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩
    exact (hMem z hz.1).1 hz
  · intro hw
    obtain ⟨z,hz,hze⟩:=hImage.symm ▸ hw.1
    exact ⟨z,(hMem z hz).2 (hze.symm ▸ hw),hze⟩

end GeneralMultibrot.ActualDLTreeHybridCorrespondence
