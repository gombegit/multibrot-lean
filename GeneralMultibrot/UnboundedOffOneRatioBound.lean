/-
Uniform bounded-ratio consequence for genuine stationary cycles in
any fixed annulus about the unit circle, away from multiplier 1.
The large ratio regime is now eliminated for every d >= 2.
-/
module
public import GeneralMultibrot.UnboundedActualCuspTransport
public import GeneralMultibrot.UnboundedPuncturedArea
public import GeneralMultibrot.UnboundedOffOneLargeIsolation

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedActualCuspTransport
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector
open UnboundedCuspOrbitGeometry UnboundedLargeIsolationComplete UnboundedLargeIsolationTransport
set_option maxHeartbeats 1000000

theorem actual_off_one_stationary_ratio_bound {d : ℕ} (hd : 2≤d)
    {ε : ℝ} (hε : 0<ε) :
    ∃ L≥1,∃ η>0,∀ (p : ℕ) (c z : ℂ) (R : ℝ),
      ExactPeriodicPoint d c z p→2≤p→MinPair d p c z R→
      ε≤‖1-cycleMultiplier d c z p‖→|‖cycleMultiplier d c z p‖-1|<η→
      Nonempty (InvariantCycleData d p c z)→R < L*‖z‖ := by
  classical
  obtain ⟨T,hT,hNo⟩ := no_stationary_off_one_sequence_large_isolation hd
  have hU := GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization
  obtain ⟨L,hL,hG⟩ := actual_large_isolation_geometry_from_ratio hU hd (by linarith : 1≤T)
  by_contra! H
  have hSeq : ∀ n : ℕ,∃ (p : ℕ) (c z : ℂ) (R : ℝ),
      ExactPeriodicPoint d c z p ∧ 2≤p ∧ MinPair d p c z R ∧
      ε≤‖1-cycleMultiplier d c z p‖ ∧
      |‖cycleMultiplier d c z p‖-1|<1/((n:ℝ)+2) ∧
      Nonempty (InvariantCycleData d p c z) ∧ (L+n)*‖z‖≤R := by
    intro n
    obtain ⟨p,c,z,R,hp,hp2,hR,haway,hclose,hA,hRat⟩ :=
      H (L+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (1/((n:ℝ)+2)) (by positivity)
    exact ⟨p,c,z,R,hp,hp2,hR,haway,hclose,hA,hRat⟩
  choose p c z R hp hp2 hR haway hclose hA hRat using hSeq
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  have hz : ∀ n,z n≠0 := fun n=>(hR n).nonzero
  have hHalf : ∀ n : ℕ,1/((n:ℝ)+2)≤(1/2:ℝ) := by
    intro n
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hlo : ∀ n,(1/2:ℝ)≤‖μ n‖ := by
    intro n
    have hh := (abs_lt.mp (hclose n)).1
    linarith [hHalf n]
  have hup : ∀ n,‖μ n‖≤2 := by
    intro n
    have hh := (abs_lt.mp (hclose n)).2
    linarith [hHalf n]
  have hm1 : ∀ n,μ n≠1 := by
    intro n hh
    have hw := haway n
    change ε≤‖1-μ n‖ at hw
    rw [hh,sub_self,norm_zero] at hw
    linarith
  have hLimit : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ht
  have hμ : Tendsto (fun n=>‖μ n‖) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) (Eventually.of_forall fun n=>by
      rw [Real.norm_eq_abs]; exact (hclose n).le) hLimit
  have hRat' : ∀ n,L+n≤R n/‖z n‖ :=
    fun n=>(le_div_iff₀ (norm_pos_iff.2 (hz n))).2 (hRat n)
  have hG0 : ∀ n,LargeIsolationGeometry d (p n) (c n) (z n) T := fun n=>
    hG (p n) (c n) (z n) (R n) (hp n) (hp2 n) (hR n) (hup n)
      (by linarith [hRat' n, Nat.cast_nonneg (α:=ℝ) n])
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have hGlarge : ∀ S : ℝ,4≤S→∀ᶠ n in 𝒰,LargeIsolationGeometry d (p n) (c n) (z n) S := by
    intro S hS
    obtain ⟨M,hM,hGeom⟩ := actual_large_isolation_geometry_from_ratio hU hd (by linarith : 1≤S)
    have hlarge : ∀ᶠ n : ℕ in atTop,M≤L+n :=
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).eventually_ge_atTop M
    filter_upwards [hlarge.filter_mono (Ultrafilter.of_le _)] with n hn
    exact hGeom (p n) (c n) (z n) (R n) (hp n) (hp2 n) (hR n) (hup n) (hn.trans (hRat' n))
  exact hNo (𝒰:=𝒰) p c z hp hz hm1 hlo hup ε hε haway
    (hμ.mono_left (Ultrafilter.of_le _)) (fun n=>Classical.choice (hA n)) hG0 hGlarge

end GeneralMultibrot.UnboundedActualCuspTransport
