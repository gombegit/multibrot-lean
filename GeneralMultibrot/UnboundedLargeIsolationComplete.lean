/-
Private GeneralMultibrot research development.
Large-isolation stationary cycle contradiction, all degrees.
The sole source geometry input is the genuine postcritical
univalence, prefix spacing and origin exclusion of Jaswal
Proposition 2.6, encoded by LargeIsolationGeometry.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationTransport
public import GeneralMultibrot.UnboundedLargeIsolationForwardReturn

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex MeasureTheory
open scoped BigOperators
namespace GeneralMultibrot.UnboundedLargeIsolationComplete
open GeneralMultibrot.Levin UnboundedNearNeutralPhaseShift UnboundedNearNeutralActualIdentity
open UnboundedNearNeutralNormalizedChain UnboundedLargeIsolationReturn UnboundedLargeIsolationModel
open UnboundedLargeIsolationResidues UnboundedLargeIsolationTransport UnboundedLargeIsolationForwardReturn
open UnboundedNearNeutralExtraction GeneralMultibrot.ActualShortestPortraitSector
set_option maxHeartbeats 2000000

theorem phase_index_inj {p i j k : ℕ} (hj : j<p) (hk : k<p)
    (h : (i+j)%p=(i+k)%p) : j=k := by
  have hmod : i+j ≡ i+k [MOD p] := h
  have hh := Nat.ModEq.add_left_cancel' i hmod
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using hh

theorem phase_orbit_eq {d p i j : ℕ} {c z : ℂ} (hp : PeriodicPointOfPeriod d c z p) :
    orbitPoint d c (orbitPoint d c z (i+1)) j=
      orbitPoint d c z ((i+j)%p+1) := by
  rw [orbitPoint_shift_comm]
  rw [show i+1+j=1+(i+j) by omega,orbitPoint_add]
  rw [orbitPoint_mod_period hp (i+j),←orbitPoint_add,Nat.add_comm 1]

theorem phase_poleCoeff_eq {d p i j : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (A : InvariantCycleData d p c z)
    (hi : i<p) (hj : j<p) :
    poleCoeff d c (orbitPoint d c z (i+1)) (poleCoeff d c z A.initialCoeff (i+1)) j=
      poleCoeff d c z A.initialCoeff ((i+j)%p+1) := by
  rw [poleCoeff_shift]
  by_cases h : i+j<p
  · rw [Nat.mod_eq_of_lt h]
    congr 1;omega
  · have hm : (i+j)%p=i+j-p := by
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+j),Nat.mod_eq_of_lt (by omega : i+j-p<p)]
    rw [hm,show i+1+j=p+(i+j-p+1) by omega,poleCoeff_add_period hp A.periodicCoeff]

/-- Pairwise separated image regions imply a multiplicity-one
transport bound. Used with the actual marked phase disks, not
with surrogate branches. -/
theorem overlap_one_of_pairwise {p : ℕ} (E : ℕ→Set ℂ)
    (h : ∀ j∈Finset.Icc 1 p,∀ k∈Finset.Icc 1 p,j≠k→Disjoint (E j) (E k)) (y : ℂ) :
    ∑ j∈Finset.Icc 1 p,(E j).indicator (fun _=>(1:ℝ)) y≤1 := by
  classical
  by_cases hy : ∃ j∈Finset.Icc 1 p,y∈E j
  · obtain ⟨j,hj,hy⟩ := hy
    rw [Finset.sum_eq_single j]
    · simp [hy]
    · intro k hk hkj
      have hn : y∉E k := fun hky=>Set.disjoint_left.1 (h j hj k hk hkj.symm) hy hky
      exact indicator_of_notMem hn _
    · intro hh
      exact (hh hj).elim
  · have hh : ∀ j∈Finset.Icc 1 p,(E j).indicator (fun _=>(1:ℝ)) y=0 := by
      intro j hj
      exact indicator_of_notMem (fun hy'=>hy ⟨j,hj,hy'⟩) _
    rw [Finset.sum_eq_zero hh]
    norm_num

/-- With the actual large-isolation geometry, there is **no**
sequence of genuine stationary exact cycles whose multipliers
tend to one. The collapse of the normalized return to identity
is produced by the real Levin mass extraction, not assumed.
The constants and the isolation threshold depend only on d. -/
theorem no_stationary_neutral_sequence_large_isolation {d : ℕ} (hd : 2≤d) :
    ∃ T≥4,∀ {ι : Type} {𝒰 : Ultrafilter ι}
      (p : ι→ℕ) (c z : ι→ℂ)
      (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
      (hz : ∀ n,z n≠0)
      (hm1 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠1)
      (hlo : ∀ n,(1/2:ℝ)≤‖cycleMultiplier d (c n) (z n) (p n)‖)
      (hup : ∀ n,‖cycleMultiplier d (c n) (z n) (p n)‖≤2)
      (hω : ∀ n,‖1-cycleMultiplier d (c n) (z n) (p n)‖≤1)
      (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) 𝒰 (𝓝 1))
      (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
      (hG : ∀ n,LargeIsolationGeometry d (p n) (c n) (z n) T),False := by
  obtain ⟨δT,TT,hδT,hTT,hTrans⟩ := actual_large_isolation_forward_transport hd
  obtain ⟨δU,TU,B,hδU,hTU,hB,hUniv⟩ := actual_isolation_forward_univalence hd
  obtain ⟨TR,k,C,hTR,hk,hC,hResid⟩ := actual_large_isolation_residue_bounds hd
  obtain ⟨TS,kS,CS,hTS,hkS,hCS,hSecond⟩ := actual_isolation_return_second_bounds hd
  let T := max 4 (max TT (max TU (max TR TS)))
  let δ := min δT δU
  have hδ : 0<δ := lt_min hδT hδU
  have hT4 : 4≤T := le_max_left _ _
  have hT_T : TT≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_U : TU≤T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_R : TR≤T := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hT_S : TS≤T := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨T,hT4,?_⟩
  intro ι 𝒰 p c z hp hz hm1 hlo hup hw hμ A hG
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  let ω := fun n=>1-μ n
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
  have hμb : Tendsto (fun n=>cycleMultiplier d (c n) (b n) (p n)) 𝒰 (𝓝 1) :=
    hμ.congr (fun n=>(hmb n).symm)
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
    change ‖ω n*(sc n*poleCoeff d (c n) (b n) (poleCoeff d (c n) (z n) (A n).initialCoeff (i n+1)) j)‖≤C
    rw [phase_poleCoeff_eq (hp n).periodic (A n) (hi n) j.isLt]
    have hj := hidx n (j:ℕ)
    exact (hResid (p n) (c n) (z n) (A n).initialCoeff (hp n) (hz n) (hm1 n) (hlo n) (hup n)
      (A n).periodicCoeff T hT_R (hG n).injective (idx n j) (by omega) (s n) (hs n) (hmin n _ hj)).1
  have hRes0 : ∀ n,k≤‖normalizedResidues d (p n) (c n) (b n) (D n).initialCoeff (sc n) (ω n) ⟨0,(hp n).1⟩‖ := by
    intro n
    change k≤‖ω n*(sc n*poleCoeff d (c n) (z n) (A n).initialCoeff (i n+1))‖
    exact (hResid (p n) (c n) (z n) (A n).initialCoeff (hp n) (hz n) (hm1 n) (hlo n) (hup n)
      (A n).periodicCoeff T hT_R (hG n).injective (i n) (by have := hi n;omega)
      (s n) (hs n) le_rfl).2 rfl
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
  have hId := actual_near_neutral_identity_extraction hd p c b hb hm0 hμb D sc ω hsc hw
    (show (0:ℝ)<2 by norm_num) hC.le hNormSep hRes
    ⟨k,hk,Eventually.of_forall fun n=>Or.inr (hRes0 n)⟩ hδ K Φ (fun _=>id) K
    (fun n x hx=>(hKa n x).differentiableAt.differentiableWithinAt)
    (fun n=> (hKb n).2) hK0 (Or.inl fun _=>⟨rfl,rfl⟩)
    (fun n x hx=>rfl) (fun n x hx=>hF n x) hFI hPole hOverlap
  apply idAt_impossible_of_second_lower K hKa hkS _ hId
  exact Eventually.of_forall fun n=>(hSecond (p n) (c n) (z n) (hp n) (hz n) (hlo n) (hup n) T
    hT_S (hG n).injective (i n) (by have := hi n;omega)).2.1

end GeneralMultibrot.UnboundedLargeIsolationComplete
