/- Rank-at-most-one is preserved under pointwise convergence
of the ACTUAL evaluated residual derivatives on one common
Banach slice. Nonzero rank must be proved separately.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {d:ℕ}{U W:Set ℂ}

def ev(z:closure W):Tan d W→L[ℂ]ℂ:=
  (BoundedContinuousFunction.evalCLM ℂ z).comp (Tan d W).subtypeL

@[simp] theorem ev_apply(z:closure W)(q:Tan d W):ev z q=q.1 z:=rfl

/-- Every 2×2 minor of actual evaluation coordinates remains zero.
This uses only directional pointwise convergence, not an
unproved norm convergence of the Banach derivatives. -/
theorem actual_nested_rank_limit_minors
    {L:ℕ→Tan d U→L[ℂ]Tan d W}{D:Tan d U→L[ℂ]Tan d W}
    (hRank:∀j,∃m:Tan d U→L[ℂ]ℂ,∃w:Tan d W,L j=m.smulRight w)
    (hLim:∀a:Tan d U,∀z:closure W,
      Tendsto (fun j=>ev z (L j a)) atTop (𝓝 (ev z (D a)))):
    ∀a b:Tan d U,∀z w:closure W,
      ev z (D a)*ev w (D b)-ev w (D a)*ev z (D b)=0:=by
  intro a b z w
  have he(j:ℕ):ev z (L j a)*ev w (L j b)-ev w (L j a)*ev z (L j b)=0:=by
    obtain ⟨m,v,h⟩:=hRank j
    rw[h]
    simp only[ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul]
    ring
  have hT:=((hLim a z).mul (hLim b w)).sub ((hLim a w).mul (hLim b z))
  exact tendsto_nhds_unique hT (by simpa only[he] using
    (tendsto_const_nhds: Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0)))

/-- If D is nonzero, all vanishing evaluation minors give an
explicit rank-one factorization with a genuine continuous linear
coordinate on Tan d W. This is exact across all evaluation
points on the fixed closure W. -/
theorem actual_nested_rank_from_minors
    {D:Tan d U→L[ℂ]Tan d W}
    (hMinor:∀a b:Tan d U,∀z w:closure W,
      ev z (D a)*ev w (D b)-ev w (D a)*ev z (D b)=0):
    D=0∨∃m:Tan d U→L[ℂ]ℂ,∃v:Tan d U,∃w:Tan d W,
      m v=1∧w≠0∧D=m.smulRight w:=by
  by_cases hD:D=0
  · exact Or.inl hD
  right
  have hV:∃v:Tan d U,D v≠0:=by
    by_contra h
    push_neg at h
    apply hD
    ext v z
    exact congrArg (fun q:Tan d W=>q.1 z) (h v)
  obtain ⟨v,hv⟩:=hV
  have hz:∃z:closure W,ev z (D v)≠0:=by
    by_contra h
    push_neg at h
    apply hv
    apply Subtype.ext
    ext z
    exact h z
  obtain ⟨z,hz⟩:=hz
  let m:Tan d U→L[ℂ]ℂ:=(ev z (D v))⁻¹•((ev z).comp D)
  have hm(a:Tan d U):m a=(ev z (D v))⁻¹*ev z (D a):=rfl
  have hmv:m v=1:=by rw[hm,inv_mul_cancel₀ hz]
  refine ⟨m,v,D v,hmv,hv,?_⟩
  ext a w
  change ev w (D a)=m a*ev w (D v)
  rw[hm]
  have he:=sub_eq_zero.1 (hMinor a v z w)
  apply (mul_left_cancel₀ hz)
  calc
    ev z (D v)*ev w (D a)=ev z (D a)*ev w (D v):=by simpa only[mul_comm] using he.symm
    _=ev z (D v)*((ev z (D v))⁻¹*ev z (D a)*ev w (D v)):=by
      rw[←mul_assoc,←mul_assoc,mul_inv_cancel₀ hz,one_mul]

/-- Exact rank dichotomy after limiting own-class projector
residual derivatives. A nonzero derivative cannot be deduced
merely from normal-family convergence. -/
theorem actual_nested_rank_one_or_zero_limit
    {L:ℕ→Tan d U→L[ℂ]Tan d W}{D:Tan d U→L[ℂ]Tan d W}
    (hRank:∀j,∃m:Tan d U→L[ℂ]ℂ,∃w:Tan d W,L j=m.smulRight w)
    (hLim:∀a:Tan d U,∀z:closure W,
      Tendsto (fun j=>ev z (L j a)) atTop (𝓝 (ev z (D a)))):
    D=0∨∃m:Tan d U→L[ℂ]ℂ,∃v:Tan d U,∃w:Tan d W,
      m v=1∧w≠0∧D=m.smulRight w:=
  actual_nested_rank_from_minors (actual_nested_rank_limit_minors hRank hLim)
end GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
