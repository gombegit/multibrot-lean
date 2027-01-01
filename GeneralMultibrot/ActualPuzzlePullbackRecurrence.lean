/-
Exact physical degree-d preimage recurrence of arbitrary landed ray
cut sets and genuine Green sublevel puzzle regions. This replaces any
symbolic tuning assumption for the actual first puzzle pullbacks.
-/
module
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualCommonInitialPortrait
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCommonInitialPortrait
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualPuzzlePullbackRecurrence
set_option maxHeartbeats 2600000

/-- The true completed external rays of a phase family, with positive
points and true landing limits, no arbitrary assigned endpoints. -/
def completeRaySet {d:ℕ} (hd:2≤d) (c:ℂ) (A:Set ℂ):Set ℂ:=
  {z | ∃u∈A,(∃t:ℝ,0<t ∧ rayPt (fun p=>globalChi d hd p.1 p.2) c u t=z) ∨
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)}

/-- Exact actual pulled unit phases of a set. -/
def pulledPhases (d n:ℕ) (A:Set ℂ):Set ℂ:={u|‖u‖=1∧u^(d^n)∈A}

/-- The true finite marked physical slit puzzle region, before taking
connected components. -/
def puzzleRegion {d:ℕ} (hd:2≤d) (c:ℂ) (A:Set ℂ) (R:ℝ):Set ℂ:=
  {z|greenPotential d c z<R}\completeRaySet hd c A

theorem pulledPhases_finite {d n:ℕ} (hd:2≤d) {A:Set ℂ} (hA:A.Finite):
    (pulledPhases d n A).Finite:=by
  refine (Levin.finite_preimage_finset (d:=d^n) (pow_pos (by omega) _) 0 hA).subset ?_
  intro u hu
  change criticalIter (d^n) 0 u∈A
  simpa [criticalIter] using hu.2

theorem pulledPhases_eventual {d n q:ℕ} {A:Set ℂ} (hA:A⊆eventualPhaseSet d 0 q):
    pulledPhases d n A⊆eventualPhaseSet d n q:=by
  intro u hu
  exact ⟨hu.1,by simpa using (hA hu.2).2⟩

theorem pulledPhases_forward_nested {d n:ℕ} {A:Set ℂ} (hF:MapsTo (fun z:ℂ=>z^d) A A):
    pulledPhases d n A⊆pulledPhases d (n+1) A:=by
  intro u hu
  refine ⟨hu.1,?_⟩
  change u^(d^(n+1))∈A
  rw [pow_succ d, pow_mul]
  exact hF hu.2

/-- Every physical point of a completed ray target, including the
actual landed vertex, has precisely a ray preimage with the correct
phase power at each prescribed physical preimage. -/
theorem completeRaySet_preimage_exact {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:∀u∈A,‖u‖=1) (n:ℕ):
    ((criticalIter d c)^[n]) ⁻¹' completeRaySet hd c A=completeRaySet hd c (pulledPhases d n A):=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  let F:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  ext z
  constructor
  · rintro ⟨u,hu,⟨t,ht,he⟩|hland⟩
    · have htG:greenPotential d c ((criticalIter d c)^[n] z)=t:=by rw [←he,ray_green hd C hc (hA u hu) ht]
      rw [greenPotential_iterate d hd c z n] at htG
      have hp:0<(d:ℝ)^n*greenPotential d c z:=by rw [htG];exact ht
      have hG:0<greenPotential d c z:=pos_of_mul_pos_right hp hD.le
      obtain ⟨v,hv,hz⟩:=exists_actual_ray_of_positive_green hd hc hG
      have hIm:=map_iterate_ray hd C hc hv hG n
      change (criticalIter d c)^[n] (rayPt χ c v (greenPotential d c z))=rayPt χ c (v^(d^n)) ((d:ℝ)^n*greenPotential d c z) at hIm
      rw [hz,htG,←he] at hIm
      have hf:=congrArg (fun z=>globalPhi d hd c z) hIm
      rw [ray_phi hd C hc (hA u hu) ht,ray_phi hd C hc (by simp [norm_pow,hv]) ht] at hf
      have hPhase:u=v^(d^n):=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hf
      exact ⟨v,⟨hv,hPhase ▸ hu⟩,Or.inl ⟨_,hG,hz⟩⟩
    · obtain ⟨θ,hθ⟩:=exists_real_angle (hA u hu)
      have hθL:θ∈landingAngles d hd c (F z):=by
        change Tendsto (rayPt χ c (phaseAngle θ)) (𝓝[>] 0) (𝓝 (F z))
        rwa [hθ]
      obtain ⟨α,hα,hP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hθL (n:=n) (x:=z) rfl
      rw [hθ] at hP
      exact ⟨phaseAngle α,⟨norm_phaseAngle α,hP.symm ▸ hu⟩,Or.inr hα⟩
  · rintro ⟨v,hv,⟨t,ht,he⟩|hland⟩
    · refine ⟨v^(d^n),hv.2,Or.inl ⟨D*t,mul_pos hD ht,?_⟩⟩
      have h:=map_iterate_ray hd C hc hv.1 ht n
      rw [he] at h
      exact h.symm
    · exact ⟨v^(d^n),hv.2,Or.inr (image_ray_lands hd C hc hv.1 n hland)⟩

/-- True depth-n ray-cut puzzle region is the exact full polynomial
preimage of the height-R level-zero region. -/
theorem actual_puzzle_region_preimage_exact {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:∀u∈A,‖u‖=1) (R:ℝ) (n:ℕ):
    ((criticalIter d c)^[n]) ⁻¹' puzzleRegion hd c A R=
      puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n):=by
  have hD:0<(d:ℝ)^n:=by positivity
  simp only [puzzleRegion,preimage_diff,completeRaySet_preimage_exact hd hc hA]
  congr 1
  ext z
  change greenPotential d c ((criticalIter d c)^[n] z)<R↔greenPotential d c z<R/(d:ℝ)^n
  rw [greenPotential_iterate d hd c z n,lt_div_iff₀ hD,mul_comm]

/-- Genuine decreasing depth puzzle regions for a forward-invariant
initial phase set. The equipotential height is the actual R/d^n. -/
theorem actual_depth_puzzle_region_nested {d:ℕ} (hd:2≤d) (c:ℂ) {A:Set ℂ}
    (hF:MapsTo (fun z:ℂ=>z^d) A A) {R:ℝ} (hR:0<R) (n:ℕ):
    puzzleRegion hd c (pulledPhases d (n+1) A) (R/(d:ℝ)^(n+1))⊆
      puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n):=by
  intro z hz
  have hzH:greenPotential d c z<R/(d:ℝ)^(n+1):=hz.1
  refine ⟨?_,?_⟩
  · change greenPotential d c z<R/(d:ℝ)^n
    apply hzH.trans_le
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤d by omega))
  · rintro ⟨u,hu,hzU⟩
    exact hz.2 ⟨u,pulledPhases_forward_nested hF hu,hzU⟩

/-- Every genuine fixed landed-phase portrait is dynamically invariant. -/
theorem actual_fixed_portrait_forward {d:ℕ} (hd:2≤d) {c x:ℂ} (hc:c∈multibrotSet d)
    (hx:orbitPoint d c x 1=x):MapsTo (fun z:ℂ=>z^d) (actualLandedPhases d hd c x) (actualLandedPhases d hd c x):=by
  intro u hu
  refine ⟨by simp [norm_pow,hu.1],?_⟩
  have he:=image_ray_lands hd (globalChart d hd) hc hu.1 1 hu.2
  rwa [pow_one,hx] at he

/-- Every true critical orbit point of a repelling infinite-orbit
parameter lies off every depth cut of any genuine fixed portrait. -/
theorem actual_criticalOrbit_avoids_fixed_depth_cut {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈RepellingInfinite d) (hx:orbitPoint d c x 1=x) {R:ℝ} (hR:0<R) (j n:ℕ):
    criticalOrbit d c j∈puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c x)) (R/(d:ℝ)^n):=by
  have h0:greenPotential d c (criticalOrbit d c j)=0:=by
    rw [greenPotential_criticalOrbit d hd,greenPotential_zero_of_mem hd hc.1,mul_zero]
  refine ⟨?_,?_⟩
  · change greenPotential d c (criticalOrbit d c j)<R/(d:ℝ)^n
    rw [h0];positivity
  · rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · have h:=ray_green hd (globalChart d hd) hc.1 hu.1 ht
      rw [he,h0] at h
      exact ht.ne' h.symm
    · have hi:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 n hLand
      have he:=tendsto_nhds_unique hi hu.2.2
      have hPer:orbitPoint d c (orbitPoint d c (criticalOrbit d c j) n) 1=
          orbitPoint d c (criticalOrbit d c j) n:=by rw [he,hx]
      exact critical_orbit_cannot_meet_preperiodic hc one_pos hPer j rfl

end GeneralMultibrot.ActualPuzzlePullbackRecurrence
