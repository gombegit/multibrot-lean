/-
Actual physical map of a round annulus onto the analytic embedded disk
complement, with exact boundary values. No choice of argument continuity
is presumed.
-/
module
public import GeneralMultibrot.ActualClosedAnnularQuotient
public import GeneralMultibrot.AnalyticRingInterpolationQC

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularMarking
open GeneralMultibrot.ActualAnalyticDiskRing GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticRingInterpolation
noncomputable section
namespace GeneralMultibrot.ActualAnnularInterpolationMap
set_option maxHeartbeats 1000000

theorem normalizedLog_open {b:ℝ} {w:ℂ} (hw:w∈roundAnnulus b) :
    normalizedLog w∈verticalStrip b := by
  have hpos : 0<‖w‖ := by linarith [hw.1]
  have h1 : 0<Real.log ‖w‖ := Real.log_pos hw.1
  have h2 : Real.log ‖w‖<2*Real.pi*b := (Real.log_lt_iff_lt_exp hpos).mpr hw.2
  have he : (normalizedLog w).re=Real.log ‖w‖/(2*Real.pi) := by
    unfold normalizedLog
    rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; ring]
    rw [Complex.div_ofReal_re,Complex.log_re]
  change 0<(normalizedLog w).re ∧ (normalizedLog w).re<b
  rw [he]
  exact ⟨div_pos h1 (by positivity),(div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr (by linarith)⟩

/-- Descend the true marked interpolation and prove exact physical
boundary matching and bijectivity of the open annulus. -/
theorem actual_annular_interpolation_map {m R P:ℂ→ℂ} {ρ h b:ℝ} (hb:0<b)
    (D:DiskRingData m ρ h R) {A B:ℝ→ℝ}
    (hP:ContinuousOn P (closedStripBand 0 h)) (hPR:EqOn P R (verticalStrip h))
    (hPper:∀z∈closedStripBand 0 h,P (z+I)=P z)
    (hAc:Continuous A) (hBc:Continuous B) (hAi:StrictMono A) (hBi:StrictMono B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1)
    (hPL:∀t:ℝ,P ((A t:ℂ)*I)=m (annularExp ((t:ℂ)*I)))
    (hPU:∀t:ℝ,P ((h:ℂ)+(B t:ℂ)*I)=(ρ:ℂ)*annularExp ((t:ℂ)*I)) :
    let G:=P ∘ mixStrip b h A B ∘ normalizedLog
    ContinuousOn G (closedAnnulus b) ∧
      (∀z∈closedStripBand 0 b,G (annularExp z)=P (mixStrip b h A B z)) ∧
      BijOn G (roundAnnulus b) (ball (0:ℂ) ρ\m '' closedBall 0 1) ∧
      (∀w:ℂ,‖w‖=1→G w=m w) ∧
      (∀w:ℂ,‖w‖=Real.exp (2*Real.pi*b)→
        G w=((ρ/Real.exp (2*Real.pi*b):ℝ):ℂ)*w) := by
  dsimp only
  let H := mixStrip b h A B
  let G := P ∘ H ∘ normalizedLog
  have hh := D.cover.pos
  have hHclosed := mixStrip_closed_bijOn hb hh hAc hBc hAi hBi hAp hBp
  have hHopen := mixStrip_open_bijOn hb hh hAc hBc hAi hBi hAp hBp
  have hHc := mixStrip_continuous b h hAc hBc
  have hHP : ContinuousOn (P ∘ H) (closedStripBand 0 b) :=
    hP.comp hHc.continuousOn hHclosed.mapsTo
  have hHPper : ∀z∈closedStripBand 0 b,(P ∘ H) (z+I)=(P ∘ H) z := by
    intro z hz
    change P (H (z+I))=P (H z)
    dsimp only [H]
    rw [mixStrip_period hAp hBp,hPper _ (hHclosed.mapsTo hz)]
  obtain ⟨hGc,hGexp⟩ := descend_closed_annulus hHP hHPper
  have hGexp' : ∀z∈closedStripBand 0 b,G (annularExp z)=P (H z) := hGexp
  have hsub : verticalStrip b⊆closedStripBand 0 b := stripBand_subset_closed 0 b
  have hGformula : ∀z∈verticalStrip b,G (annularExp z)=R (H z) := by
    intro z hz
    rw [hGexp' z (hsub hz),hPR (hHopen.mapsTo hz)]
  have hGmap : MapsTo G (roundAnnulus b) (ball (0:ℂ) ρ\m '' closedBall 0 1) := by
    intro w hw
    have hw0 : w≠0 := by
      intro hn
      have h1 := hw.1
      rw [hn,norm_zero] at h1
      norm_num at h1
    rw [←annularExp_normalizedLog hw0,hGformula _ (normalizedLog_open hw)]
    exact D.cover.maps (hHopen.mapsTo (normalizedLog_open hw))
  have hGi : InjOn G (roundAnnulus b) := by
    intro w hw v hv he
    let z := normalizedLog w
    let t := normalizedLog v
    have hz := normalizedLog_open hw
    have ht := normalizedLog_open hv
    have hw0 : w≠0 := norm_pos_iff.mp (by linarith [hw.1])
    have hv0 : v≠0 := norm_pos_iff.mp (by linarith [hv.1])
    have he' : R (H z)=R (H t) := by
      rw [←hGformula z hz,←hGformula t ht]
      simpa [z,t,annularExp_normalizedLog hw0,annularExp_normalizedLog hv0] using he
    obtain ⟨n,hn⟩ := D.fibers _ (hHopen.mapsTo hz) _ (hHopen.mapsTo ht) he'
    have hHper : ∀z∈verticalStrip b,H (z+I)=H z+I := fun z _=>mixStrip_period hAp hBp z
    have ht' : H t=H (z+(n:ℂ)*I) := hn.trans (extend_log_deck_int hHper hz n).symm
    have heq : t=z+(n:ℂ)*I := hHopen.injOn ht (strip_add_int_deck hz n) ht'
    have hwEq : annularExp z=w := annularExp_normalizedLog hw0
    have hvEq : annularExp t=v := annularExp_normalizedLog hv0
    rw [heq,strip_period_int (fun z _=>annularExp_period z) hz n] at hvEq
    exact hwEq.symm.trans hvEq
  have hGs : SurjOn G (roundAnnulus b) (ball (0:ℂ) ρ\m '' closedBall 0 1) := by
    intro y hy
    obtain ⟨u,hu,he⟩ := D.surj y hy
    obtain ⟨z,hz,hzu⟩ := hHopen.surjOn hu
    refine ⟨annularExp z,annularExp_maps hz,?_⟩
    rw [hGformula z hz]
    change R (mixStrip b h A B z)=y
    rw [hzu,he]
  refine ⟨hGc,hGexp',⟨hGmap,hGi,hGs⟩,?_,?_⟩
  · intro w hw
    have hw0 : w≠0 := by exact norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    let z := normalizedLog w
    have hz0 : z.re=0 := by
      unfold z normalizedLog
      rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; ring]
      rw [Complex.div_ofReal_re,Complex.log_re,hw]
      simp
    have hz : z∈closedStripBand 0 b := ⟨hz0.ge,hz0 ▸ hb.le⟩
    have he : z=(z.im:ℂ)*I := by apply Complex.ext <;> simp [hz0]
    have hHw : H z=(A z.im:ℂ)*I := by
      conv_lhs => rw [he]
      exact mixStrip_maps_boundary_left _
    have hzexp : annularExp z=w := annularExp_normalizedLog hw0
    have hM : annularExp ((z.im:ℂ)*I)=w := by rwa [←he]
    change G w=m w
    calc G w=G (annularExp z) := by rw [hzexp]
      _=P (H z) := hGexp' z hz
      _=m w := by rw [hHw,hPL,hM]
  · intro w hw
    have hw0 : w≠0 := norm_pos_iff.mp (by rw [hw]; positivity)
    let z := normalizedLog w
    have hzr : z.re=b := by
      unfold z normalizedLog
      rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; ring]
      rw [Complex.div_ofReal_re,Complex.log_re,hw]
      simp
    have hz : z∈closedStripBand 0 b := ⟨hzr ▸ hb.le,hzr.le⟩
    have he : z=(b:ℂ)+(z.im:ℂ)*I := by apply Complex.ext <;> simp [hzr]
    have hHw : H z=(h:ℂ)+(B z.im:ℂ)*I := by
      conv_lhs => rw [he]
      exact mixStrip_maps_boundary_right hb _
    have hzexp : annularExp z=w := annularExp_normalizedLog hw0
    have hScale : annularExp (b:ℂ)=((Real.exp (2*Real.pi*b):ℝ):ℂ) := by
      unfold annularExp
      rw [show 2*(Real.pi:ℂ)*(b:ℂ)=((2*Real.pi*b:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_exp]
    have hzfactor : w=((Real.exp (2*Real.pi*b):ℝ):ℂ)*annularExp ((z.im:ℂ)*I) := by
      rw [←hzexp]
      conv_lhs => rw [he]
      rw [show annularExp ((b:ℂ)+(z.im:ℂ)*I)=annularExp (b:ℂ)*annularExp ((z.im:ℂ)*I) by unfold annularExp; rw [mul_add,exp_add],hScale]
    change G w=((ρ/Real.exp (2*Real.pi*b):ℝ):ℂ)*w
    calc G w=G (annularExp z) := by rw [hzexp]
      _=P (H z) := hGexp' z hz
      _=(ρ:ℂ)*annularExp ((z.im:ℂ)*I) := by rw [hHw,hPU]
      _=_ := by
        rw [hzfactor]
        push_cast
        field_simp [show (Real.exp (2*Real.pi*b):ℂ)≠0 by exact_mod_cast (Real.exp_pos _).ne']

end GeneralMultibrot.ActualAnnularInterpolationMap
