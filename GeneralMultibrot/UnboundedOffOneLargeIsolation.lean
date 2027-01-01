/-
Actual off-one unit-multiplier stationary exclusion for arbitrarily
isolated phases in every unicritical degree. Uses true normalized
disks, pole separation, and the nonlinear return polynomial model.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationComplete
public import GeneralMultibrot.UnboundedIsolatedPowerLimit

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex MeasureTheory
open scoped BigOperators
namespace GeneralMultibrot.UnboundedLargeIsolationComplete
open GeneralMultibrot.Levin UnboundedNearNeutralPhaseShift UnboundedNearNeutralActualIdentity
open UnboundedNearNeutralNormalizedChain UnboundedLargeIsolationReturn UnboundedLargeIsolationModel
open UnboundedLargeIsolationResidues UnboundedLargeIsolationTransport UnboundedLargeIsolationForwardReturn
open UnboundedNearNeutralExtraction GeneralMultibrot.ActualShortestPortraitSector
open UnboundedPolynomialLimitExtraction
set_option maxHeartbeats 2000000
theorem no_stationary_off_one_sequence_large_isolation {d : ℕ} (hd : 2≤d) :
    ∃ T≥4,∀ {ι : Type} {𝒰 : Ultrafilter ι}
      (p : ι→ℕ) (c z : ι→ℂ)
      (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
      (hz : ∀ n,z n≠0)
      (hm1 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠1)
      (hlo : ∀ n,(1/2:ℝ)≤‖cycleMultiplier d (c n) (z n) (p n)‖)
      (hup : ∀ n,‖cycleMultiplier d (c n) (z n) (p n)‖≤2)
      (ε : ℝ) (hε : 0<ε)
      (hω : ∀ n,ε≤‖1-cycleMultiplier d (c n) (z n) (p n)‖)
      (hμ : Tendsto (fun n=>‖cycleMultiplier d (c n) (z n) (p n)‖) 𝒰 (𝓝 1))
      (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
      (hG : ∀ n,LargeIsolationGeometry d (p n) (c n) (z n) T)
      (hGlarge : ∀ S : ℝ,4≤S→∀ᶠ n in 𝒰,LargeIsolationGeometry d (p n) (c n) (z n) S),False := by
  obtain ⟨δT,TT,hδT,hTT,hTrans⟩ := actual_large_isolation_forward_transport hd
  obtain ⟨δU,TU,B,hδU,hTU,hB,hUniv⟩ := actual_isolation_forward_univalence hd
  obtain ⟨TR,k,C,hTR,hk,hC,hResid⟩ := actual_large_isolation_residue_bounds hd
  let T := max 4 (max TT (max TU TR))
  let δ := min δT δU
  have hδ : 0<δ := lt_min hδT hδU
  have hT4 : 4≤T := le_max_left _ _
  have hT_T : TT≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_U : TU≤T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_R : TR≤T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨T,hT4,?_⟩
  intro ι 𝒰 p c z hp hz hm1 hlo hup ε hε hw hμ A hG hGlarge
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  let ω := fun n=>(1-μ n)/3
  have hUpos : ∀ n,∀ i ≤ p n-1,0 < isoUnit d (c n) (z n) i :=
    fun n i hi=>(phase_unit_ball_covered hT4 (hz n) hi (hG n)).1
  have hChoose : ∀ n,∃ i<p n,∀ j<p n,isoUnit d (c n) (z n) i≤ isoUnit d (c n) (z n) j := by
    intro n
    have hne : (Finset.range (p n)).Nonempty := Finset.nonempty_range_iff.2 (hp n).1.ne'
    obtain ⟨i,hi,hj⟩ := Finset.exists_min_image (Finset.range (p n))
      (isoUnit d (c n) (z n)) hne
    exact ⟨i,Finset.mem_range.1 hi,fun j hj'=>hj j (Finset.mem_range.2 hj')⟩
  choose i hi hmin using hChoose
  let s : ι→ℝ := fun n=>isoUnit d (c n) (z n) (i n)
  let sc : ι→ℂ := fun n=>s n
  let b := fun n=>orbitPoint d (c n) (z n) (i n+1)
  let D := fun n=>shiftedInvariantCycleData (hp n) (A n) (i n+1)
  have hb : ∀ n,ExactPeriodicPoint d (c n) (b n) (p n) := fun n=>exact_periodic_shift (hp n) _
  have hmb : ∀ n,cycleMultiplier d (c n) (b n) (p n)=μ n :=
    fun n=>cycleMultiplier_periodic_shift (hp n).periodic _
  have hμb : Tendsto (fun n=>‖cycleMultiplier d (c n) (b n) (p n)‖) 𝒰 (𝓝 1) :=
    hμ.congr (fun n=>congrArg norm (hmb n).symm)
  have hm0 : ∀ n,cycleMultiplier d (c n) (b n) (p n)≠0 := by
    intro n h
    have hh := hlo n
    change (1/2:ℝ)≤‖μ n‖ at hh
    rw [←hmb n,h,norm_zero] at hh
    linarith
  have hs : ∀ n,0<s n := fun n=>hUpos n (i n) (by have := hi n;omega)
  have hsc : ∀ n,sc n≠0 := fun n=>Complex.ofReal_ne_zero.2 (hs n).ne'
  have hI : ∀ n, isolationSlope d (c n) (z n) (i n)≠0 :=
    fun n=>norm_pos_iff.1 (hs n)
  let O := fun n j=>ball (orbitPoint d (c n) (z n) (j+1)) (isoUnit d (c n) (z n) j)
  have hDij : ∀ n,∀ j<p n,∀ k<p n,j≠k→Disjoint (O n j) (O n k) := by
    intro n j hj k hk hne
    exact actual_phase_units_disjoint hd (hp n) (hz n) (hup n) hT4 (hG n) j (by omega) k (by omega) hne
  let idx := fun n j=>(i n+j)%p n
  have hidx : ∀ n j,idx n j<p n := fun n j=>Nat.mod_lt _ (hp n).1
  have hMark : ∀ n j,orbitPoint d (c n) (b n) j=orbitPoint d (c n) (z n) (idx n j+1) :=
    fun n j=>phase_orbit_eq (hp n).periodic
  have hNormSep : ∀ n,∀ j k' : Fin (p n),j≠k'→
      (2:ℝ)≤‖normalizedPoles d (p n) (c n) (b n) (sc n) j-
        normalizedPoles d (p n) (c n) (b n) (sc n) k'‖ := by
    intro n j k' hjk
    have hne : idx n j≠idx n k' := fun he=>hjk (Fin.ext (phase_index_inj j.isLt k'.isLt he))
    have hj := hidx n j
    have hk' := hidx n k'
    have hh := (disjoint_ball_ball_iff (hUpos n _ (by omega : idx n j ≤ p n-1))
      (hUpos n _ (by omega : idx n k'≤p n-1))).1 (hDij n _ hj _ hk' hne)
    rw [dist_eq_norm] at hh
    unfold normalizedPoles
    rw [←sub_div,sub_sub_sub_cancel_right,norm_div,hMark,hMark]
    change 2≤‖orbitPoint d (c n) (z n) (idx n j+1)-orbitPoint d (c n) (z n) (idx n k'+1)‖/‖(s n:ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n),le_div_iff₀ (hs n)]
    have h1 := hmin n _ hj
    have h2 := hmin n _ hk'
    change _≤‖orbitPoint d (c n) (z n) (idx n j+1)-orbitPoint d (c n) (z n) (idx n k'+1)‖ at hh
    change s n≤_ at h1 h2
    linarith
  have hRes : ∀ n j,‖normalizedResidues d (p n) (c n) (b n) (D n).initialCoeff (sc n) (ω n) j‖≤C := by
    intro n j
    change ‖((1-μ n)/3)*(sc n*poleCoeff d (c n) (b n) (poleCoeff d (c n) (z n) (A n).initialCoeff (i n+1)) j)‖≤C
    rw [phase_poleCoeff_eq (hp n).periodic (A n) (hi n) j.isLt]
    have hj := hidx n j
    have hh := (hResid (p n) (c n) (z n) (A n).initialCoeff (hp n) (hz n) (hm1 n) (hlo n) (hup n)
      (A n).periodicCoeff T hT_R (hG n).injective (idx n j) (by omega) (s n) (hs n) (hmin n _ hj)).1
    change ‖(1-μ n)*(sc n*poleCoeff d (c n) (z n) (A n).initialCoeff (idx n j+1))‖≤C at hh
    rw [div_mul_eq_mul_div,norm_div]
    have h3 : ‖(3:ℂ)‖=3 := by norm_num
    rw [h3]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans hh
  have hOm : ∀ n,‖ω n‖≤1 := by
    intro n
    change ‖(1-μ n)/3‖≤1
    rw [norm_div,show ‖(3:ℂ)‖=3 by norm_num,div_le_one (by norm_num : (0:ℝ)<3)]
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [hup n])
  have hAnchor : ∃ k>0,∀ᶠ n in 𝒰,k≤‖ω n‖ := by
    refine ⟨ε/3,by positivity,Eventually.of_forall fun n=>?_⟩
    change ε/3≤‖(1-μ n)/3‖
    rw [norm_div,show ‖(3:ℂ)‖=3 by norm_num]
    exact div_le_div_of_nonneg_right (hw n) (by norm_num)
  have hFar : ∀ R : ℝ,∀ᶠ n in 𝒰,∀ j : Fin (p n),j.val≠0→
      R<‖normalizedPoles d (p n) (c n) (b n) (sc n) j‖ := by
    intro R
    let S := max 1 (R+1)
    have hS : 1≤S := le_max_left _ _
    filter_upwards [hGlarge (4*S) (by linarith)] with n hn
    intro j hj
    have h0 : idx n j≠i n := by
      have hidx0 : idx n 0=i n := by simp [idx,Nat.mod_eq_of_lt (hi n)]
      rw [←hidx0]
      exact fun he=>hj (phase_index_inj j.isLt (hp n).1 he)
    have hsep := actual_phase_scaled_units_disjoint hd (hp n) (hz n) (hup n) hS le_rfl hn
      (idx n j) (by have := hidx n j;omega) (i n) (by have := hi n;omega) h0
    have hU₁ : 0<S*isoUnit d (c n) (z n) (idx n j) := mul_pos (by linarith)
      (hUpos n _ (by have := hidx n j;omega))
    have hU₂ : 0<S*isoUnit d (c n) (z n) (i n) := mul_pos (by linarith) (hs n)
    have hh := (disjoint_ball_ball_iff hU₁ hU₂).1 hsep
    rw [dist_eq_norm] at hh
    have h1 := hmin n _ (hidx n j)
    have h2 : R+1≤S := le_max_right _ _
    change R<‖(orbitPoint d (c n) (b n) j-b n)/sc n‖
    rw [norm_div,hMark,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n),lt_div_iff₀ (hs n)]
    change _ < ‖orbitPoint d (c n) (z n) (idx n j+1)-orbitPoint d (c n) (z n) (i n+1)‖
    change s n≤_ at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤S by linarith)]
  let K := fun n=>isoReturn d (c n) (z n) (p n) (i n)
  let Φ := fun n x=>b n+sc n*x
  have hKb : ∀ n,InjOn (K n) (ball (0:ℂ) δ) ∧ ∀ w∈ball (0:ℂ) δ,‖K n w‖≤B := by
    intro n
    obtain ⟨h1,h2⟩ := hUniv (p n) (c n) (z n) (hp n) (hz n) (hlo n) (hup n) T hT_U
      (hG n).injective (i n) (by have := hi n;omega)
    exact ⟨h1.mono (ball_subset_ball (min_le_right _ _)),fun w hw'=>h2 w (ball_subset_ball (min_le_right _ _) hw')⟩
  have hKa : ∀ n w,AnalyticAt ℂ (K n) w := fun n=>isoReturn_analytic (hI n)
  have hK0 : ∀ n,K n 0=0 := fun n=>isoReturn_zero (hp n).periodic
  have hF : ∀ n x,orbitPoint d (c n) (Φ n x) (p n)=b n+sc n*K n x := by
    intro n x
    unfold Φ K isoReturn b
    change _=orbitPoint d (c n) (z n) (i n+1)+sc n*((orbitPoint d (c n)
      (orbitPoint d (c n) (z n) (i n+1)+sc n*x) (p n)-orbitPoint d (c n) (z n) (i n+1))/sc n)
    field_simp [hsc n]
    ring
  have hFI : ∀ n,InjOn (fun x=>orbitPoint d (c n) (Φ n x) (p n)) (ball (0:ℂ) δ\{0}) := by
    intro n x hx y hy he
    change orbitPoint d (c n) (Φ n x) (p n)=orbitPoint d (c n) (Φ n y) (p n) at he
    rw [hF,hF] at he
    exact (hKb n).1 hx.1 hy.1 (mul_left_cancel₀ (hsc n) (add_left_cancel he))
  have hTrans' : ∀ n,∀ x∈ball (0:ℂ) δ,∀ j ≤ p n,
      orbitPoint d (c n) (Φ n x) j∈O n (idx n j) := by
    intro n x hx j hj
    exact hTrans (p n) (c n) (z n) (hp n) (hz n) (hup n) T hT_T (hG n)
      (i n) (by have := hi n;omega) x (ball_subset_ball (min_le_left _ _) hx) j hj
  have hIdx0 : ∀ n,idx n 0=i n := fun n=>by simp [idx,Nat.mod_eq_of_lt (hi n)]
  have hIdxp : ∀ n,idx n (p n)=i n := fun n=>by simp [idx,Nat.mod_eq_of_lt (hi n)]
  have hPole : ∀ n,∀ x∈ball (0:ℂ) δ\{0},
      orbitPoint d (c n) (Φ n x) (p n)∉range ((D n).fluxData (hb n)).b := by
    intro n x hx he
    obtain ⟨j,hj⟩ := he
    change orbitPoint d (c n) (b n) j=orbitPoint d (c n) (Φ n x) (p n) at hj
    by_cases h0 : j.val=0
    · rw [h0,orbitPoint_zero,hF] at hj
      have hh : sc n*K n x=0 := by linear_combination -hj
      have hKz := (mul_eq_zero.1 hh).resolve_left (hsc n)
      have heq := (hKb n).1 hx.1 (mem_ball_self hδ) (hKz.trans (hK0 n).symm)
      exact hx.2 heq
    · have h1 := hTrans' n x hx.1 (p n) le_rfl
      have hnj : idx n j≠i n := by
        rw [←hIdx0 n]
        exact fun hh=>h0 (phase_index_inj j.isLt (hp n).1 hh)
      rw [hIdxp] at h1
      have h2 : orbitPoint d (c n) (b n) j∈O n (idx n j) := by
        rw [hMark]
        exact mem_ball_self (hUpos n _ (by have := hidx n j;omega))
      rw [hj] at h2
      exact Set.disjoint_left.1 (hDij n (idx n j) (hidx n _) (i n) (hi n) hnj) h2 h1
  have hOverlap : ∀ n y,∑ j∈Finset.Icc 1 (p n),
      ((fun x=>orbitPoint d (c n) (Φ n x) j) '' (ball (0:ℂ) δ\{0})).indicator
       (fun _=>(1:ℝ)) y≤(1:ℕ) := by
    intro n y
    simp only [Nat.cast_one]
    apply overlap_one_of_pairwise
    intro j hj k hk' hjk
    have hj' := Finset.mem_Icc.1 hj
    have hk := Finset.mem_Icc.1 hk'
    have hne : idx n j≠idx n k := by
      intro he
      by_cases h1 : j=p n
      · rw [h1,hIdxp,←hIdx0 n] at he
        have hh : k<p n := by omega
        have he' := phase_index_inj (hp n).1 hh he
        omega
      · by_cases h2 : k=p n
        · rw [h2,hIdxp,←hIdx0 n] at he
          have hh : j<p n := by omega
          have he' := phase_index_inj hh (hp n).1 he
          omega
        · exact hjk (phase_index_inj (by omega) (by omega) he)
    exact (hDij n _ (hidx n _) _ (hidx n _) hne).mono (by
      rintro _ ⟨x,hx,rfl⟩;exact hTrans' n x hx.1 j hj'.2) (by
      rintro _ ⟨x,hx,rfl⟩;exact hTrans' n x hx.1 k hk.2)
  obtain ⟨P,hPd,hConv⟩ := actual_isolated_power_limit hd p c z i hp hz hup hμ
    (fun n=>by have := hi n;omega) hI hGlarge hδ
  exact actual_forward_polynomial_limit_contradiction hd p c b hb hm0 hμb D sc ω hsc hOm
    (show (0:ℝ)<2 by norm_num) hC.le hNormSep hRes hFar hAnchor hδ K Φ
    (fun n x hx=>(hKa n x).differentiableAt.differentiableWithinAt)
    hK0 (fun n x hx=>rfl) (fun n x hx=>hF n x) hFI hPole hOverlap
    P (hPd ▸ hd) hConv

end GeneralMultibrot.UnboundedLargeIsolationComplete
