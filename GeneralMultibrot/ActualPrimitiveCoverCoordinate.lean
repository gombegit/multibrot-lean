/- Exact height scaling of a genuinely marked finite holomorphic cover.
The source normalization degree is computed from actual physical fibers
in PrimitivePhysicalLocalDegreeWidth. No assumption of an affine
covering coordinate is made. -/
module
public import GeneralMultibrot.ActualPrimitiveStripGain
public import GeneralMultibrot.PrimitivePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitivePeripheralWidth GeneralMultibrot.ActualPrimitiveStripGain
namespace GeneralMultibrot.ActualPrimitiveCoverCoordinate
set_option maxHeartbeats 1600000

/-- The true horizontal marked holomorphic degree-one end map becomes
a vertical holomorphic end map, retaining uniform low behavior. -/
theorem rotate_horizontal_endMap {h k:ℝ}{T:ℂ→ℂ}
    (Td:DifferentiableOn ℂ T (S h))(Tm:MapsTo T (S h) (S k))
    (Tp:∀z∈S h,T (z+1)=T z+1)
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε):
    EndMap (fun z=>-I*T (I*z)) h:=by
  have hm:MapsTo (fun z:ℂ=>I*z) (verticalStrip h) (S h):=fun z hz=>by simpa [S,verticalStrip] using hz
  have hPer:=actual_peripheral_lift_int_shift (e:=1) (by simpa using Tp)
  refine ⟨(Td.comp (by fun_prop) hm).const_mul _,?_,?_,?_⟩
  · intro z hz n
    rw [show I*(z+(n:ℂ)*I)=I*z+(-n:ℤ) by push_cast;linear_combination n*Complex.I_sq]
    rw [hPer _ (hm hz)]
    push_cast
    ring
  · intro z hz
    simpa [Complex.mul_re] using (Tm (hm hz)).1
  · intro ε hε
    obtain ⟨δ,hδ,hLow⟩:=Tlow ε hε
    exact ⟨δ,hδ,fun z hz hzr=>by simpa [Complex.mul_re] using hLow _ (hm hz) (by simpa using hzr)⟩

/-- Actual normalized cover height is the exact degree times physical
source height for every point of the global universal strips. -/
theorem actual_horizontal_cover_height_scaling {h k:ℝ}{T R:ℂ→ℂ}{e:ℤ}
    (hh:0<h)(hk:0<k)(he:0<e)
    (Td:DifferentiableOn ℂ T (S h))(Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε):
    ∀z∈S h,(T z).im=(e:ℝ)*z.im:=by
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have heC:(e:ℂ)≠0:=by exact_mod_cast he.ne'
  have hKH:k=(e:ℝ)*h:=exact_cover_height hh hk he Td Rd Tm Rm hRT hTR Tp
  have Rlow:=cover_inverse_low hh he Td Tm Rm hRT hTR Tp Tlow
  have Rp:=actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  let A:ℂ→ℂ:=fun z=>T z/(e:ℂ)
  let B:ℂ→ℂ:=fun z=>R ((e:ℂ)*z)
  have hImA (z:ℂ):(A z).im=(T z).im/(e:ℝ):=by simp [A,div_intCast_im]
  have hMulIm(z:ℂ):((e:ℂ)*z).im=(e:ℝ)*z.im:=by simp [Complex.mul_im]
  have hScale:MapsTo (fun z:ℂ=>(e:ℂ)*z) (S h) (S k):=by
    intro z hz
    change 0<((e:ℂ)*z).im ∧ ((e:ℂ)*z).im<k
    rw [hMulIm,hKH]
    exact ⟨mul_pos heR hz.1,mul_lt_mul_of_pos_left hz.2 heR⟩
  have hAm:MapsTo A (S h) (S h):=by
    intro z hz
    change 0<(A z).im ∧ (A z).im<h
    rw [hImA]
    refine ⟨div_pos (Tm hz).1 heR,(div_lt_iff₀ heR).2 ?_⟩
    rw [mul_comm,←hKH]
    exact (Tm hz).2
  have hBm:MapsTo B (S h) (S h):=Rm.comp hScale
  have hAp:∀z∈S h,A (z+1)=A z+1:=by
    intro z hz
    dsimp [A]
    rw [Tp z hz]
    field_simp
  have hBp:∀z∈S h,B (z+1)=B z+1:=by
    intro z hz
    dsimp [B]
    rw [mul_add,mul_one,Rp _ (hScale hz)]
  have hAl:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(A z).im<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hL⟩:=Tlow (ε*(e:ℝ)) (mul_pos hε heR)
    exact ⟨δ,hδ,fun z hz hzi=>by rw [hImA];exact (div_lt_iff₀ heR).2 (hL z hz hzi)⟩
  have hBl:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(B z).im<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hL⟩:=Rlow ε hε
    refine ⟨δ/(e:ℝ),div_pos hδ heR,fun z hz hzi=>hL _ (hScale hz) ?_⟩
    rw [hMulIm,mul_comm]
    exact (lt_div_iff₀ heR).1 hzi
  let G:ℂ→ℂ:=fun z=>-I*A (I*z)
  let H:ℂ→ℂ:=fun z=>-I*B (I*z)
  have hA:=rotate_horizontal_endMap (Td.div_const (e:ℂ)) hAm hAp hAl
  have hB:=rotate_horizontal_endMap (Rd.comp (by fun_prop) hScale) hBm hBp hBl
  have hsm:MapsTo (fun z:ℂ=>I*z) (verticalStrip h) (S h):=fun z hz=>by simpa [verticalStrip,S] using hz
  have hG:MapsTo G (verticalStrip h) (verticalStrip h):=fun z hz=>by simpa [G,verticalStrip,S] using hAm (hsm hz)
  have hH:MapsTo H (verticalStrip h) (verticalStrip h):=fun z hz=>by simpa [H,verticalStrip,S] using hBm (hsm hz)
  have hInv:∀z∈verticalStrip h,H (G z)=z:=by
    intro z hz
    dsimp [H,G,B,A]
    rw [show I*(-I*(T (I*z)/(e:ℂ)))=T (I*z)/(e:ℂ) by linear_combination (-(T (I*z)/(e:ℂ)))*I_sq,
      mul_div_cancel₀ _ heC,hRT _ (hsm hz)]
    linear_combination (-z)*I_sq
  have hE:=actual_end_inverse_height hA hB hG hH hInv
  intro z hz
  have hzr:(-I)*z∈verticalStrip h:=by simpa [S,verticalStrip] using hz
  have heq:=hE ((-I)*z) hzr
  have hRot:I*(-I*z)=z:=by linear_combination (-z)*I_sq
  change (-I*A (I*(-I*z))).re=(-I*z).re at heq
  rw [hRot] at heq
  simp only [Complex.mul_re,neg_re,I_re,neg_zero,zero_mul,neg_im,I_im,neg_one_mul,sub_neg_eq_add,zero_add] at heq
  rw [hImA] at heq
  rw [div_eq_iff heR.ne'] at heq
  simpa [mul_comm] using heq

end GeneralMultibrot.ActualPrimitiveCoverCoordinate
