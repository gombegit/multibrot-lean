/- The actual positive-residue global hybrid chart agrees with
the true local relative return on an open neighborhood of its
entire compact phase, and all prescribed finitely many iterates
there. A small literal model Green collar lies entirely within
that neighborhood. Thus normalized ray/equipotential reference
paths transport through this true finite local conjugacy. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkContext
public import GeneralMultibrot.ActualDLActualTree
@[expose] public section
noncomputable section
open Set Function Topology Complex Filter
open GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualDLContextFiniteConjugacy
set_option maxHeartbeats 1800000

/-- Exact local one-return and finite-iterate conjugacy near the
actual whole positive phase. -/
theorem actual_context_finite_conjugacy {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(s:ℕ):
    let F:ℂ→ℂ:=(criticalIter d c)^[p]
    let g:=criticalIter d a
    ∃W:Set ℂ,IsOpen W∧C.K⊆W∧∀z∈W,∀j≤s,C.H (F^[j] z)=g^[j] (C.H z):=by
  let f:=criticalIter d c
  let F:ℂ→ℂ:=f^[p]
  let g:=criticalIter d a
  let G:ℂ→ℂ:=f^[p-C.i.val-1]
  have hGK:MapsTo G C.K (littleFill C.P.L):=by
    intro z hz
    change z∈f^[C.i.val+1] ''littleFill C.P.L at hz
    obtain ⟨v,hv,rfl⟩:=hz
    change f^[p-C.i.val-1] (f^[C.i.val+1] v)∈littleFill C.P.L
    rw[←iterate_add_apply,show p-C.i.val-1+(C.i.val+1)=p by have:=C.i.isLt;omega]
    exact littleFill_return_invariant C.P.L hv
  have hFK:MapsTo F C.K C.K:=by
    intro z hz
    change z∈f^[C.i.val+1] ''littleFill C.P.L at hz
    obtain ⟨v,hv,rfl⟩:=hz
    refine ⟨F v,littleFill_return_invariant C.P.L hv,?_⟩
    change f^[C.i.val+1] (f^[p] v)=f^[p] (f^[C.i.val+1] v)
    rw[←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  let U:=C.U∩F⁻¹'C.U∩G⁻¹'C.P.L.U
  have hU:IsOpen U:=(C.Uopen.inter (C.Uopen.preimage (return_continuous d c p))).inter
    (C.P.L.Uopen.preimage (return_continuous d c (p-C.i.val-1)))
  have hKU:C.K⊆U:=fun z hz=>⟨⟨C.Ksub hz,C.Ksub (hFK hz)⟩,littleFill_subset_U C.P.L (hGK hz)⟩
  have hComm:∀z∈U,C.H (F z)=g (C.H z):=by
    intro z hz
    have he:G (F z)=F (G z):=by dsimp[G,F];rw[←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
    rw[C.eq hz.1.2,C.eq hz.1.1]
    change C.J (G (F z))=g (C.J (G z))
    rw[he];exact C.conj _ hz.2
  let W:=⋂j∈Finset.range (s+1),(F^[j])⁻¹'U
  have hW:IsOpen W:=isOpen_biInter_finset fun j _=>hU.preimage ((return_continuous d c p).iterate j)
  have hKW:C.K⊆W:=fun z hz=>mem_iInter₂.2 fun j _=>hKU ((hFK.iterate j) hz)
  refine ⟨W,hW,hKW,?_⟩
  intro z hz j
  induction j with
  | zero=>simp
  | succ j ih=>
    intro hj
    have hIn:F^[j] z∈U:=mem_iInter₂.1 hz j (Finset.mem_range.2 (by omega))
    rw[iterate_succ_apply',iterate_succ_apply',hComm _ hIn,ih (by omega)]

/-- Every sufficiently small nonnegative Green sublevel is
contained in any prescribed open neighborhood of the actual
filled model. This uses the compact height-one sublevel and
the strict positivity of Green outside the filled set. -/
theorem actual_small_green_neighborhood {d:ℕ}(hd:2≤d)(a:ℂ){U:Set ℂ}
    (hU:IsOpen U)(hKU:filledJuliaSet d a⊆U):
    ∃ε>0,∀z:ℂ,greenPotential d a z≤ε→z∈U:=by
  let T:={z:ℂ|greenPotential d a z∈Icc (0:ℝ) 1}\U
  have hTc:IsCompact T:=(isCompact_greenSet hd a (I:=Icc 0 1) isCompact_Icc).diff hU
  by_cases hT:T.Nonempty
  · obtain ⟨z,hz,hMin⟩:=hTc.exists_isMinOn hT ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hzK:z∉filledJuliaSet d a:=fun h=>hz.2 (hKU h)
    have hPos:0<greenPotential d a z:=greenPotential_pos_of_not_mem_filled hd hzK
    let ε:=greenPotential d a z/2
    refine ⟨ε,half_pos hPos,?_⟩
    intro v hv
    by_contra h
    have hvT:v∈T:=⟨⟨greenPotential_nonneg d hd a v,hv.trans (le_trans (by dsimp[ε];linarith) hz.1.2)⟩,h⟩
    have he:greenPotential d a z≤greenPotential d a v:=hMin hvT
    dsimp[ε] at hv
    linarith
  · refine ⟨1,one_pos,?_⟩
    intro z hz
    by_contra h
    exact hT ⟨z,⟨⟨greenPotential_nonneg d hd a z,hz⟩,h⟩⟩

/-- Exact low model collar and real inverse chart at every point
of it. All return iterates j≤s are the true physical conjugates.
-/ 
theorem actual_context_low_model_conjugacy {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(s:ℕ):
    ∃ε>0,∀z:ℂ,greenPotential d a z≤ε→∀j≤s,
      ((criticalIter d c)^[p])^[j] (C.H.symm z)=C.H.symm ((criticalIter d a)^[j] z):=by
  obtain ⟨W,hW,hKW,hConj⟩:=actual_context_finite_conjugacy C s
  have hHWo:IsOpen (C.H ''W):=C.H.isOpenMap _ hW
  have hModel:filledJuliaSet d a⊆C.H ''W:=C.Himg ▸ image_mono hKW
  obtain ⟨ε,hε,hLow⟩:=actual_small_green_neighborhood hd a hHWo hModel
  refine ⟨ε,hε,?_⟩
  intro z hz j hj
  obtain ⟨w,hw,rfl⟩:=hLow z hz
  rw[C.H.symm_apply_apply]
  exact C.H.injective (by rw[hConj _ hw j hj,C.H.apply_symm_apply])

end GeneralMultibrot.ActualDLContextFiniteConjugacy
