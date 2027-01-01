/-
Explicit radial/angular interpolation of the true oriented end markings.
No covering monodromy or quasiconformal extension theorem is assumed.
-/
module
public import GeneralMultibrot.ActualAnalyticOuterTransition
public import GeneralMultibrot.RigidityBeltrami

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound
noncomputable section
namespace GeneralMultibrot.AnalyticRingInterpolation
set_option maxHeartbeats 1000000

/-- A continuous degree-one angular lift is onto the real line. -/
theorem periodic_real_surjective {A:ℝ→ℝ} (hA:Continuous A)
    (hp:∀t:ℝ,A (t+1)=A t+1) : Surjective A := by
  have hN : ∀n:ℕ,A (n:ℝ)=A 0+n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [hp,ih]; ring
  have hNeg : ∀n:ℕ,A (-(n:ℝ))=A 0-n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := hp (-(n:ℝ)-1)
      rw [sub_add_cancel,ih] at he
      push_cast
      rw [show -((n:ℝ)+1)=-(n:ℝ)-1 by ring]
      linarith
  have hZ : ∀ n:ℤ,A (n:ℝ)=A 0+n := by
    intro n
    cases n with
    | ofNat n => simpa using hN n
    | negSucc n => simpa [sub_eq_add_neg] using hNeg (n+1)
  intro y
  let n := ⌊y-A 0⌋
  have hn0 := Int.floor_le (y-A 0)
  have hn1 := Int.lt_floor_add_one (y-A 0)
  have hy : y∈Icc (A (n:ℝ)) (A ((n+1:ℤ):ℝ)) := by
    rw [hZ,hZ]
    push_cast
    exact ⟨by dsimp [n]; linarith,by dsimp [n]; linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc
    (show (n:ℝ)≤((n+1:ℤ):ℝ) by push_cast; linarith) hA.continuousOn hy
  exact ⟨t,he⟩

/-- The angular interpolation is a strictly increasing degree-one
lift at every radial level, including the endpoints. -/
def mixAngle (A B:ℝ→ℝ) (x t:ℝ) : ℝ := (1-x)*A t+x*B t

theorem mixAngle_strictMono {A B:ℝ→ℝ} {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (hA:StrictMono A) (hB:StrictMono B) :
    StrictMono (mixAngle A B x) := by
  intro t s hts
  have h1:=hA hts
  have h2:=hB hts
  by_cases hx0:x=0
  · simpa [mixAngle,hx0] using h1
  · have hp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    change (1-x)*A t+x*B t<(1-x)*A s+x*B s
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by linarith [hx.2])) (mul_lt_mul_of_pos_left h2 hp)

theorem mixAngle_period {A B:ℝ→ℝ} (hA:∀t:ℝ,A (t+1)=A t+1)
    (hB:∀t:ℝ,B (t+1)=B t+1) (x t:ℝ) :
    mixAngle A B x (t+1)=mixAngle A B x t+1 := by
  unfold mixAngle
  rw [hA,hB]; ring

theorem mixAngle_continuous {A B:ℝ→ℝ} (hA:Continuous A) (hB:Continuous B) (x:ℝ) :
    Continuous (mixAngle A B x) := by unfold mixAngle; fun_prop

def mixStrip (b h:ℝ) (A B:ℝ→ℝ) (z:ℂ) : ℂ :=
  ((h*(z.re/b):ℝ):ℂ)+((mixAngle A B (z.re/b) z.im:ℝ):ℂ)*I

@[simp] theorem mixStrip_re (b h:ℝ) (A B:ℝ→ℝ) (z:ℂ) :
    (mixStrip b h A B z).re=h*(z.re/b) := by simp [mixStrip]

@[simp] theorem mixStrip_im (b h:ℝ) (A B:ℝ→ℝ) (z:ℂ) :
    (mixStrip b h A B z).im=mixAngle A B (z.re/b) z.im := by simp [mixStrip]

theorem mixStrip_continuous (b h:ℝ) {A B:ℝ→ℝ} (hA:Continuous A) (hB:Continuous B) :
    Continuous (mixStrip b h A B) := by unfold mixStrip mixAngle; fun_prop

theorem mixStrip_period {b h:ℝ} {A B:ℝ→ℝ}
    (hA:∀t:ℝ,A (t+1)=A t+1) (hB:∀t:ℝ,B (t+1)=B t+1) (z:ℂ) :
    mixStrip b h A B (z+I)=mixStrip b h A B z+I := by
  apply Complex.ext
  · simp
  · simp [mixAngle_period hA hB]

/-- The strip interpolation is an actual bijection, including both
closed boundary lines; the compact quotient therefore has no folding. -/
theorem mixStrip_closed_bijOn {b h:ℝ} (hb:0<b) (hh:0<h)
    {A B:ℝ→ℝ} (hAc:Continuous A) (hBc:Continuous B)
    (hAi:StrictMono A) (hBi:StrictMono B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1) :
    BijOn (mixStrip b h A B) (closedStripBand 0 b) (closedStripBand 0 h) := by
  have hx : ∀z∈closedStripBand 0 b,z.re/b∈Icc (0:ℝ) 1 := by
    intro z hz
    exact ⟨div_nonneg hz.1 hb.le,(div_le_one hb).mpr hz.2⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    change 0≤(mixStrip b h A B z).re ∧ (mixStrip b h A B z).re≤h
    rw [mixStrip_re]
    exact ⟨mul_nonneg hh.le (hx z hz).1,by nlinarith [(hx z hz).2]⟩
  · intro z hz w hw he
    have hre := congrArg Complex.re he
    simp only [mixStrip_re] at hre
    have hrew : z.re/b=w.re/b := mul_left_cancel₀ hh.ne' hre
    have him := congrArg Complex.im he
    simp only [mixStrip_im] at him
    rw [←hrew] at him
    have heq := (mixAngle_strictMono (hx z hz) hAi hBi).injective him
    exact Complex.ext ((div_left_inj' hb.ne').mp hrew) heq
  · intro w hw
    let x := w.re/h
    have hx : x∈Icc (0:ℝ) 1 := ⟨div_nonneg hw.1 hh.le,(div_le_one hh).mpr hw.2⟩
    obtain ⟨t,ht⟩ := periodic_real_surjective (mixAngle_continuous hAc hBc x)
      (mixAngle_period hAp hBp x) w.im
    let z : ℂ := ((b*x:ℝ):ℂ)+(t:ℂ)*I
    have hzr : z.re=b*x := by simp [z]
    have hzi : z.im=t := by simp [z]
    have hzxb : z.re/b=x := by rw [hzr,mul_comm,mul_div_cancel_right₀ _ hb.ne']
    refine ⟨z,?_,?_⟩
    · change 0≤z.re ∧ z.re≤b
      rw [hzr]
      exact ⟨mul_nonneg hb.le hx.1,by nlinarith [hx.2]⟩
    · apply Complex.ext
      · rw [mixStrip_re,hzxb]
        dsimp [x]
        field_simp
      · rw [mixStrip_im,hzxb,hzi,ht]

/-- Restriction to the actual open logarithmic annulus is a bijection. -/
theorem mixStrip_open_bijOn {b h:ℝ} (hb:0<b) (hh:0<h)
    {A B:ℝ→ℝ} (hAc:Continuous A) (hBc:Continuous B)
    (hAi:StrictMono A) (hBi:StrictMono B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1) :
    BijOn (mixStrip b h A B) (verticalStrip b) (verticalStrip h) := by
  have hc := mixStrip_closed_bijOn hb hh hAc hBc hAi hBi hAp hBp
  have hsub : verticalStrip b⊆closedStripBand 0 b := stripBand_subset_closed 0 b
  refine ⟨?_,hc.injOn.mono hsub,?_⟩
  · intro z hz
    change 0<(mixStrip b h A B z).re ∧ (mixStrip b h A B z).re<h
    rw [mixStrip_re]
    exact ⟨mul_pos hh (div_pos hz.1 hb), by nlinarith [(div_lt_one hb).mpr hz.2]⟩
  · intro w hw
    obtain ⟨z,hz,hzw⟩ := hc.surjOn ⟨hw.1.le,hw.2.le⟩
    have he := congrArg Complex.re hzw
    simp only [mixStrip_re] at he
    refine ⟨z,⟨?_,?_⟩,hzw⟩
    · by_contra! hn
      have h1 := mul_nonpos_of_nonneg_of_nonpos hh.le (div_nonpos_of_nonpos_of_nonneg hn hb.le)
      linarith [hw.1]
    · by_contra! hn
      have h1 := (one_le_div hb).mpr hn
      nlinarith [hw.2]

theorem mixStrip_maps_boundary_left {b h:ℝ} {A B:ℝ→ℝ} (t:ℝ) :
    mixStrip b h A B ((t:ℂ)*I)=(A t:ℂ)*I := by
  apply Complex.ext <;> simp [mixAngle]

theorem mixStrip_maps_boundary_right {b h:ℝ} (hb:0<b) {A B:ℝ→ℝ} (t:ℝ) :
    mixStrip b h A B ((b:ℂ)+(t:ℂ)*I)=(h:ℂ)+(B t:ℂ)*I := by
  apply Complex.ext <;> simp [mixAngle,hb.ne']

end GeneralMultibrot.AnalyticRingInterpolation
