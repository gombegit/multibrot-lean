/-
SPDX-License-Identifier: Apache-2.0
Primitive planar width comparison. The finite covering multiplies
the actual marked annular width by its positive peripheral degree;
identity inclusion of a punctured subdomain only increases width.
This works with arbitrary physical full continua, not LC boundaries.
-/
module
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip strip_degree_bound)
namespace GeneralMultibrot.PrimitivePeripheralWidth
noncomputable section
set_option maxHeartbeats 3000000

/-- The analytic strip-degree estimate in the actual canonical
horizontal convention. -/
theorem horizontal_degree_bound {h k : ℝ} {e : ℤ} (hh : 0<h) (he : 0<e)
    {T : ℂ→ℂ} (Td : DifferentiableOn ℂ T (S h)) (Tm : MapsTo T (S h) (S k))
    (Tp : ∀ z∈S h,T (z+1)=T z+e) : (e:ℝ)*h≤k := by
  let g : ℂ→ℂ := fun s=>-I*T (I*s)
  have hsm : MapsTo (fun s : ℂ=>I*s) (verticalStrip h) (S h) := by
    intro s hs
    simpa [verticalStrip,S] using hs
  have gd : DifferentiableOn ℂ g (verticalStrip h) :=
    (Td.comp (by fun_prop) hsm).const_mul _
  have gm : MapsTo g (verticalStrip h) (verticalStrip k) := fun s hs=>by
    simpa [g,verticalStrip,S] using Tm (hsm hs)
  have hm (z : ℂ) (hz : z∈S h) : T (z-1)=T z-e := by
    have heq := Tp (z-1) (by simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem hz (-1:ℤ))
    rw [sub_add_cancel] at heq
    linear_combination -heq
  have gp : ∀ s∈verticalStrip h,g (s+I)=g s+(((e:ℝ):ℂ))*I := by
    intro s hs
    dsimp [g]
    rw [show I*(s+I)=I*s-1 by linear_combination I_sq,hm _ (hsm hs)]
    push_cast
    ring
  exact strip_degree_bound hh (by exact_mod_cast he) gd gm gp

/-- The actual biholomorphic cover lift and its inverse prove equality
of strip moduli, not merely one direction of monotonicity. -/
theorem exact_cover_height {h k : ℝ} {e : ℤ} (hh : 0<h) (hk : 0<k) (he : 0<e)
    {T R : ℂ→ℂ} (Td : DifferentiableOn ℂ T (S h))
    (Rd : DifferentiableOn ℂ R (S k))
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e) :
    k=(e:ℝ)*h := by
  have he' : (0:ℝ)<e := by exact_mod_cast he
  have h1 := horizontal_degree_bound hh he Td Tm Tp
  have Rp := actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  let U : ℂ→ℂ := fun z=>R ((e:ℂ)*z)
  have hm : MapsTo (fun z : ℂ=>(e:ℂ)*z) (S (k/(e:ℝ))) (S k) := by
    intro z hz
    change 0<((e:ℂ)*z).im ∧ ((e:ℂ)*z).im<k
    have hz0 : 0<z.im := hz.1
    have hzK : z.im<k/(e:ℝ) := hz.2
    rw [mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
    exact ⟨mul_pos he' hz0,by linarith [(lt_div_iff₀ he').mp hzK]⟩
  have Ud : DifferentiableOn ℂ U (S (k/(e:ℝ))) := Rd.comp (by fun_prop) hm
  have Um : MapsTo U (S (k/(e:ℝ))) (S h) := Rm.comp hm
  have Up : ∀ z∈S (k/(e:ℝ)), U (z+1)=U z+(1:ℤ) := by
    intro z hz
    dsimp [U]
    rw [mul_add,mul_one,Rp _ (hm hz)]
    simp
  have h₂ := horizontal_degree_bound (div_pos hk he') (show (0:ℤ)<1 by norm_num) Ud Um Up
  simp only [Int.cast_one,one_mul] at h₂
  exact le_antisymm (by linarith [(div_le_iff₀ he').mp h₂]) h1

/-- Inverse low uniformity follows from the actual reflected periodic
marking. The source physical boundary need not be locally connected. -/
theorem cover_inverse_low {h k : ℝ} {e : ℤ} (hh : 0<h) (he : 0<e)
    {T R : ℂ→ℂ} (Td : DifferentiableOn ℂ T (S h))
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε) :
    ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε := by
  have Ti : InjOn T (S h) := fun z hz w hw hEq=>by rw [←hRT z hz,←hRT w hw,hEq]
  obtain ⟨G,b,_,Gd,Gi,GE,Gneg,bc,_,bp,Gax,_⟩ :=
    actual_reflected_peripheral_boundary hh he Td Tm Ti Tp Tlow
  have bs := actual_periodic_real_cover_surjective he bc bp
  have Rlim (y : ℝ) : ∃ x : ℝ,Tendsto R (𝓝[S k] (y:ℂ)) (𝓝 (x:ℂ)) := by
    obtain ⟨x,rfl⟩ := bs y
    exact ⟨x,actual_reflected_cover_inverse_mark hh hRT Gd Gi GE Gneg Gax x⟩
  exact actual_reflected_inverse_low (h:=h) he (actual_peripheral_reverse_deck Tm Rm hRT hTR Tp) Rlim

/-- Inclusion of the same physical hole end after removing more holes
has the correct reciprocal-width monotonicity, with a genuinely marked
degree-one lift from the common exterior coordinate. -/
theorem same_hole_width_inclusion {K Y Y' : Set ℂ}
    {φ θ P Q : ℂ→ℂ} {h k : ℝ}
    (E : ExteriorPair K φ θ) (hY : Y⊆Kᶜ) (hY' : Y'⊆Kᶜ) (hsub : Y⊆Y')
    (A : UniversalEnd Y (𝓝ˢ K) θ P h) (B : UniversalEnd Y' (𝓝ˢ K) θ Q k) :
    1/k≤1/h := by
  obtain ⟨T,Td,Tm,_,Tp,_⟩ := actual_ordinary_marked_lift E hY hY' A B
    (J:=id) differentiableOn_id hsub (O:=univ) Filter.univ_mem (fun _ _=>rfl)
  have hhk : h≤k := by
    have := horizontal_degree_bound A.af.h_pos (e:=1) (by norm_num) Td Tm (by simpa using Tp)
    simpa using this
  exact one_div_le_one_div_of_le A.af.h_pos hhk

end
end GeneralMultibrot.PrimitivePeripheralWidth
