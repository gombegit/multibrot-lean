/-
The actual compact inverse-fiber degree is bounded by the reduced
model iterate, using the genuine entire parent phase chart. This
bound is independent of the absolute polynomial return period.
-/
module
public import GeneralMultibrot.ActualDLAllTimeTreeTransfer
public import GeneralMultibrot.ActualDLInverseOrdinaryDegree
public import GeneralMultibrot.ActualSelectedDiskCapture
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLAllTimeTreeTransfer GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLReducedLocalDegree
set_option maxHeartbeats 1000000

/-- Inject the actual selected compact fiber into the regular
fiber of the true normalized relative polynomial iterate. -/
theorem actual_reduced_fiber_degree_le {d p s:ℕ}(hd:2≤d)(hp:0<p){c a:ℂ}
    {K P L:Set ℂ}{J:ℂ→ℂ}(hSub:K⊆P)(hJ:InjOn J P)
    (hInv:MapsTo ((criticalIter d c)^[p]) P P)
    (hConj:∀z∈P,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    {w:ℂ}(hw:J w∉criticalValueSet d a s):
    {z:ℂ|z∈K∧(criticalIter d c)^[p*s] z=w}.ncard≤d^s:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let C:Set ℂ:={z|z∈K∧f^[p*s] z=w}
  let D:Set ℂ:={z|g^[s] z=J w}
  have hCsub:C⊆P:=fun _ hz=>hSub hz.1
  have hJiter:∀i:ℕ,∀z∈P,J (F^[i] z)=g^[i] (J z):=by
    intro i;induction i with
    | zero=>intro z hz;rfl
    | succ i ih=>intro z hz;rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hInv.iterate i) hz),ih _ hz]
  have hMap:J ''C⊆D:=by
    rintro _ ⟨z,hz,rfl⟩
    change g^[s] (J z)=J w
    rw[←hJiter _ _ (hCsub hz),←iterate_mul]
    exact congrArg J hz.2
  have hDF:D.Finite:=actual_iterate_fiber_finite hd a (J w) s
  calc
    C.ncard=(J ''C).ncard:=((hJ.mono hCsub).ncard_image).symm
    _≤D.ncard:=ncard_le_ncard hMap hDF
    _=d^s:=by change Nat.card {z:ℂ//g^[s] z=J w}=d^s;exact iterate_fiber_natCard (by omega) a s (J w) hw

/-- Version for every positive old residue, whose actual
normalization is J∘f^[p−1−i]. The p*s physical return is exactly
s model iterates on that residue. -/
theorem actual_reduced_phase_fiber_degree_le {d p s:ℕ}(hd:2≤d)(hp:0<p)
    {c a:ℂ}{K L P:Set ℂ}{J:ℂ→ℂ}
    (hInv:MapsTo ((criticalIter d c)^[p]) L L)
    (hConj:∀z∈L,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hTail:∀i:Fin p,MapsTo ((criticalIter d c)^[p-1-i.val]) ((criticalIter d c)^[i.val] ''P) L)
    (i:Fin p)(hKP:K⊆(criticalIter d c)^[i.val] ''P)
    (hJ:InjOn (J∘(criticalIter d c)^[p-1-i.val]) ((criticalIter d c)^[i.val] ''P))
    {w:ℂ}(hw:J ((criticalIter d c)^[p-1-i.val] w)∉criticalValueSet d a s):
    {z:ℂ|z∈K∧(criticalIter d c)^[p*s] z=w}.ncard≤d^s:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let H:ℂ→ℂ:=J∘f^[p-1-i.val]
  let C:Set ℂ:={z|z∈K∧f^[p*s] z=w}
  let D:Set ℂ:={z|g^[s] z=H w}
  have hCP:C⊆f^[i.val] ''P:=fun _ hz=>hKP hz.1
  have hMap:H ''C⊆D:=by
    rintro _ ⟨z,hz,rfl⟩
    have h:=actual_old_phase_chart_advance hp hInv hConj hTail i (hCP hz) (p*s)
    have hm:(i.val+p*s)%p=i.val:=by simp[Nat.mod_eq_of_lt i.isLt]
    have hdiv:(i.val+p*s)/p=s:=by rw[Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,zero_add]
    rw[hm,hdiv,hz.2] at h
    exact h.symm
  have hDF:D.Finite:=actual_iterate_fiber_finite hd a (H w) s
  calc
    C.ncard=(H ''C).ncard:=((hJ.mono hCP).ncard_image).symm
    _≤D.ncard:=ncard_le_ncard hMap hDF
    _=d^s:=by change Nat.card {z:ℂ//g^[s] z=H w}=d^s;exact iterate_fiber_natCard (by omega) a s (H w) hw

end GeneralMultibrot.ActualDLReducedLocalDegree
