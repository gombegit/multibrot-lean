/- True general-degree parent Stage C. All k·n marks are actual members
of the physically aligned phase charts. The explicit quantitative
negative return model controls every prior mark and the terminal one.
A different genuine initial Riemann chart is handled by exact rotation. -/
module
public import GeneralMultibrot.ActualPhaseMarkBound
public import GeneralMultibrot.ActualBasinRadialInvariant
public import GeneralMultibrot.SatelliteStageCMarkControls
public import GeneralMultibrot.SatelliteActualOrbitCorrection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval Real
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization
open GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2200000

lemma physical_width_to_half_holo {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    DifferentiableOn ℂ (toHalfPlane t) (ball 0 1) := by
  unfold toHalfPlane
  exact ((SatelliteTwoCoords.cay_diff.comp (show DifferentiableOn ℂ (fun z:ℂ=>-z) (ball 0 1) by fun_prop)
    (by intro z hz;simpa [mem_ball_zero_iff] using hz)).div_const _)

lemma width_to_half_bij {t:ℝ}(ht:0≤t)(ht':t<1):
    BijOn (toHalfPlane t) (ball (0:ℂ) 1) Hp:=by
  refine ⟨width_to_half_maps ht ht',?_,?_⟩
  · intro a ha b hb he
    have h:=congrArg (fromHalfPlane t) he
    rwa [width_from_to ht ht' ha,width_from_to ht ht' hb] at h
  · intro z hz
    exact ⟨fromHalfPlane t z,width_from_half_maps ht ht' hz,width_to_from ht ht' hz⟩

/-- The normalized critical-basin coordinate has true fixed point at
the origin, and its physical sequence is the exact modeled orbit. -/
theorem physical_negative_open_chart {d n:ℕ}(hd:2≤d){c ξ:ℂ}(hξ:‖ξ‖=1){q:ℝ}(hq:0<q)(hq1:q<1)
    {Φ:ℂ→ℂ}(hΦ:Conf Φ (fatouComponent d c 0))(hΦ0:Φ Complex.I=0)
    (hConj:∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z)):
    let P:=Φ∘toHalfPlane (radius q)
    DifferentiableOn ℂ P (ball 0 1) ∧ BijOn P (ball 0 1) (criticalPhase d c 0)∧
      (criticalIter d c)^[n] (P 0)=P 0 ∧
      ∀ j:ℕ,P (marks d ξ q j)=orbitPoint d c 0 (j*n):=by
  intro P
  have ht:=radius_in q hq hq1
  have hΦB:BijOn Φ Hp (criticalPhase d c 0):=by
    rw [criticalPhase_zero,←hΦ.img]
    exact ⟨mapsTo_image _ _,hΦ.inj,surjOn_image _ _⟩
  refine ⟨hΦ.diff.comp (physical_width_to_half_holo ht.1.le ht.2)
    (width_to_half_maps ht.1.le ht.2),hΦB.comp (width_to_half_bij ht.1.le ht.2),?_,?_⟩
  · have hW:toHalfPlane (radius q) 0∈Hp:=width_to_half_maps ht.1.le ht.2 (mem_ball_self one_pos)
    change (criticalIter d c)^[n] (Φ (toHalfPlane (radius q) 0))=Φ (toHalfPlane (radius q) 0)
    rw [hConj _ hW]
    unfold normalizedReturn
    rw [width_from_to ht.1.le ht.2 (mem_ball_self one_pos)]
    have h0:complexDiskReturn d (radius q) 0=0:=by simp [complexDiskReturn]
    rw [h0,mul_zero]
  · intro j
    have h:= (SatelliteActualOrbitCorrection.actual_orbit_marks (d:=d) (p:=n) hd hξ hq hq1 hΦ0 hConj j).1
    rw [←iterate_mul] at h
    change Φ (toHalfPlane (radius q) (marks d ξ q j))=(criticalIter d c)^[j*n] 0
    rw [Nat.mul_comm] at h;exact h.symm

/-- Complete actual geometric parent correction with the true
degree-d negative return chart. Its length is uniformly O_d(q^-4)
times the old physical length plus one. -/
theorem actual_negative_stage_C {d n k:ℕ}(hd:2≤d)(hk:2≤k){c:ℂ}(hc:c∈attractingPeriodLocus d n)
    (A:HyperbolicMultiplierChart d n c){μ:ℂ}(hμ:μ∈ball (0:ℂ) 1)
    {ξ:ℂ}(hξ:IsPrimitiveRoot ξ k){q:ℝ}(hq:0<q)
    (hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000)
    {Φ:ℂ→ℂ}(hΦ:Conf Φ (fatouComponent d (A.ψ μ) 0))(hΦ0:Φ Complex.I=0)
    (hConj:∀ z∈Hp,(criticalIter d (A.ψ μ))^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z)):
    let p:=A.ψ μ
    let P:=Φ∘toHalfPlane (radius q)
    let a:=P 0
    let δ:=δd d
    let K:=8192+32768*(7*π+21-2*Real.log δ)/δ+32
    ∃ B:ℕ→ℂ→ℂ,∃ hB:JordanChart (B 0),
      EqOn (B 0) P (ball 0 1) ∧
      BijOn (B 0) (ball 0 1) (criticalPhase d p 0)∧
      ∃ L:ℂ,exp L=chi q (marks d ξ q k)∧L.re≤0∧
        δ≤‖exp L‖∧‖exp L‖≤1-δ∧ |L.im|≤π/2∧
      ∀ (D:ClosedBasinDisc (criticalPhase d p 0) a)
        (u₀:ℂ)(hu₀:‖u₀‖=1)(y:ℂ)(R₀:Path (D.Ψ u₀) y),
        (∀ t i,i<n→R₀ t∉criticalPhase d p i)→
      ∀ ℓ:ℝ,0≤ℓ→
        Short (cycleMarkSet d p a n)ᶜ (ed (cycleMarkSet d p a n))
          ((D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu₀).trans R₀) ℓ→
      ∃ u:ℂ,∃ hu:‖u‖=1, B 0 u=D.Ψ u₀∧
      ∃ R:Path (B 0 u) y,(∀ t,R t=R₀ t)∧
      ∀ θ:ℝ,exp (θ*Complex.I)=chi q u→|θ|≤10→
      ∃ γ:Path (orbitPoint d p 0 (k*n)) y,
        (∀ t,γ t∉criticalPrefixSet d p (k*n))∧
        Short (criticalPrefixSet d p (k*n))ᶜ (ed (criticalPrefixSet d p (k*n))) γ (K/q^4*(1+ℓ))∧
        (∀ t:unitInterval,2*(t:ℝ)≤1→γ t=B 0 (kap q L θ (2*(t:ℝ))))∧
        (∀ t:unitInterval,∀ ht:1/2<(t:ℝ),γ t=R ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩):=by
  intro p P a δ K
  have hn:=A.center_exact.1
  obtain ⟨hδ,hδ1,hq2,hAll,hPrior,hCut,L,hLog,hL,hLow,hHigh,hArg,hLNorm⟩:=actual_stage_C_mark_controls hd hk hξ hq hs
  have hq1:q<1:=hq2.trans_lt (by norm_num)
  have hξ1:‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  obtain ⟨hP,hPB,hFix,hMarks⟩:=physical_negative_open_chart (d:=d) (n:=n) hd hξ1 hq hq1 hΦ hΦ0 hConj
  obtain ⟨a₀,ha₀,hPer,hMult,hMu,h0,hCycle,hDist,hJ⟩:=actual_hyperbolic_phase_geometry hd hc A μ hμ
  have haU:a∈criticalPhase d p 0:=hPB.mapsTo (mem_ball_self one_pos)
  have haEq:criticalPhase d p 0=fatouComponent d p a₀:=(connectedComponentIn_eq ha₀)
  have haa:a=a₀:=actual_attracting_return_fixed_unique hd hn hPer.periodic.2 hMult (haEq ▸ haU) hFix
  obtain ⟨B,S,hB,hBΦ,hOld,hBs,hBj,hNew,hOnly⟩:=
    actual_all_phase_mark_bound hd hn (show 0<k by omega) h0 hCycle hDist hJ hP hPB (rfl: P 0=a) hFix
      (marks d ξ q) hq (fun j hj=>⟨hAll j hj,hMarks j⟩)
  have hBzero:B 0 0=a:=hBΦ (mem_ball_self one_pos)
  refine ⟨B,hB,hBΦ,hBs 0 hn,L,hLog,hL,hLow,hHigh,hArg,?_⟩
  intro D u₀ hu₀ y R₀ hR₀ ℓ hℓ hShort
  have hDo:BijOn D.Ψ (ball 0 1) (criticalPhase d p 0):=D.ψbij.congr (fun x hx=>(D.eqOpen hx).symm)
  obtain ⟨ω,hω,hRot⟩:=actual_closed_chart_rotation D.jordan hB hDo (hBs 0 hn)
    ((closedDisc_zero D).trans hBzero.symm)
  let u:=ω*u₀
  have hu:‖u‖=1:=by dsimp [u];rw [norm_mul,hω,hu₀,one_mul]
  have hLand:B 0 u=D.Ψ u₀:=(hRot u₀ (mem_closedBall_zero_iff.2 hu₀.le)).symm
  let R:Path (B 0 u) y:=R₀.cast hLand rfl
  refine ⟨u,hu,hLand,R,fun _=>rfl,?_⟩
  intro θ hθ hθ10
  have hRad:∀ t:unitInterval,D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu₀ t=
      hB.rad (q:=1/2) (by norm_num) (by norm_num) hu t:=
    actual_same_center_radial_path D.jordan hB hDo (hBs 0 hn) ((closedDisc_zero D).trans hBzero.symm) hu₀ hu hLand.symm
  have hShort':Short (Sys.marks n B)ᶜ (ed (Sys.marks n B)) ((hB.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ:=by
    rw [hOld]
    refine short_of_eq ?_ hShort
    intro t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact hRad _
    · rfl
  let E:=criticalPrefixSet d p (k*n)
  let Q:=range fun j:Fin k=>marks d ξ q j
  have hQ (v:ℂ)(hv:v∈Q):‖v‖≤1-q∧(chi q v=0∨‖chi q v-1‖≤δ/8):=by
    obtain ⟨j,rfl⟩:=hv;exact ⟨hAll j j.isLt.le,hPrior j j.isLt⟩
  have hR (t:unitInterval)(i:ℕ)(hi:i<n)(v:ℂ)(hv:‖v‖<1):B i v≠R t:=by
    intro he
    exact hR₀ t i hi (he ▸ (hBs i hi).mapsTo (mem_ball_zero_iff.2 hv))
  have hEn:E.Nonempty:=criticalPrefixSet_nonempty _ _ (Nat.mul_pos (by omega) hn)
  have hGeo:=actual_stage_C_geometry S hB hq hq2 hδ hδ1 (criticalPrefixSet_finite _ _ _) hEn
    hNew hQ hOnly (hAll k le_rfl) hu hL hLog hθ hLow hHigh hArg R hR hℓ hShort'
  let kapPath:=kapP hq (by linarith) hL ((hAll k le_rfl).trans (by linarith)) hu.le hLog hθ
  let γ₀:Path (B 0 (marks d ξ q k)) y:=(mapOn kapPath hB.cont (fun t=>mem_closedBall_zero_iff.2
      (kap_norm hq (by linarith) hL t.property.1))).trans R
  let γ:Path (orbitPoint d p 0 (k*n)) y:=γ₀.cast (hBj k le_rfl).symm rfl
  have hpi:=Real.pi_pos
  have hLogB:2*‖π*Complex.I-L‖+2*|θ-π|+1≤7*π+21-2*Real.log δ:=by
    have hT:=norm_sub_le (π*Complex.I) L
    rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hpi.le] at hT
    have hh:|θ-π|≤|θ|+|π|:=abs_sub θ π
    rw [abs_of_pos hpi] at hh
    have hLNorm':‖L‖≤-Real.log δ+π/2:=hLNorm
    nlinarith
  have hCost:(8192+32768*(2*‖π*Complex.I-L‖+2*|θ-π|+1)/δ+32)/q^4*(1+ℓ)≤K/q^4*(1+ℓ):=by
    dsimp [K]
    gcongr
  have hS:Short Eᶜ (ed E) γ (K/q^4*(1+ℓ)):=by
    apply (short_cast _ _ _).2
    exact hGeo.mono hCost
  refine ⟨γ,hS.mem,hS,?_,?_⟩
  · intro t ht
    change γ₀ t=_
    dsimp [γ₀]
    rw [Path.trans_apply]
    have ht':(t:ℝ)≤1/2:=by linarith
    rw [dif_pos ht']
    rfl
  · intro t ht
    change γ₀ t=_
    dsimp [γ₀]
    rw [Path.trans_apply,dif_neg (not_le_of_gt ht)]

end GeneralMultibrot.ActualMotionQuasisymmetry
