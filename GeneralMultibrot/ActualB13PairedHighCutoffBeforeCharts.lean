/- All actual ROOT bushes of the shifted model tower are retained.
Uniform small root ordinary collars lie in their own disjoint
B9 physical hosts. A single high cutoff bounds the finitely many
root hosts on both sides and hence all nested collars. -/
module
public import GeneralMultibrot.ActualPhaseAB10DescendantPiece
public import GeneralMultibrot.ActualB13RootChartHighCutoff
public import GeneralMultibrot.ActualPhaseAB10TowerCollars
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000

theorem actual_all_round_collars_in_their_root_host
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)(hδ:0≤δ)
    {r:ℝ}(hRoot:∀i,roundInside (T.K 0 i) (T.θ 0 i) r⊆M.D 0 i):
    ∀n i,roundInside (T.K n i) (T.θ n i) r⊆M.D 0 ⟨i.val%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩:=by
  intro n i
  have hN : ∀ j : Fin (T.p n), T.K n j ⊆ T.K 0 ⟨j.val%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩ := by
    rw [← Nat.zero_add n]
    intro j
    exact (M.actual_residue_descendant_nesting hδ 0 n j).1
  exact (actual_round_inside_mono (T.flower_geometry hc n i).1 (hN i) (T.exterior n i) (T.exterior _ _)).trans (hRoot _)

theorem actual_paired_high_cutoff_before_calibrated_charts
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb δA δB R₀A R₀B γA γB L:ℝ}
    (A:Tower hd a bound Ba)(Z:Tower hd b bound Bb)
    (MA:Metrics A δA R₀A γA)(MZ:Metrics Z δB R₀B γB)
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hBA:0<Ba)(hBB:0<Bb)(hδA:0≤δA)(hδB:0≤δB)(hRA:1<R₀A)(hRB:1<R₀B)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)(δmin:ℝ):
    ∃Rcap H:ℝ,1<Rcap∧Rcap≤R₀A∧Rcap≤R₀B∧0<H∧δmin≤H∧
      Pairwise (Disjoint on fun i:Fin (A.p 0)=>roundInside (A.K 0 i) (A.θ 0 i) Rcap)∧
      Pairwise (Disjoint on fun i:Fin (Z.p 0)=>roundInside (Z.K 0 i) (Z.θ 0 i) Rcap)∧
      (∀n i,∀z∈roundInside (A.K n i) (A.θ n i) Rcap,greenPotential d a z<H)∧
      (∀n i,∀z∈roundInside (Z.K n i) (Z.θ n i) Rcap,greenPotential d b z<H):=by
  classical
  let sA:ℝ:=1/(4*Ba)
  let sB:ℝ:=1/(4*Bb)
  have hsA:0<sA:=by dsimp[sA];positivity
  have hsB:0<sB:=by dsimp[sB];positivity
  have hsBA:sA<1/(2*Ba):=by dsimp[sA];apply (div_lt_div_iff₀ (by positivity) (by positivity)).2;linarith
  have hsBB:sB<1/(2*Bb):=by dsimp[sB];apply (div_lt_div_iff₀ (by positivity) (by positivity)).2;linarith
  let Acap:=1+Real.exp (-(32*Real.pi*L^2/sA+1))
  let Bcap:=1+Real.exp (-(32*Real.pi*L^2/sB+1))
  have hAcap:1<Acap:=by dsimp[Acap];linarith[Real.exp_pos (-(32*Real.pi*L^2/sA+1))]
  have hBcap:1<Bcap:=by dsimp[Bcap];linarith[Real.exp_pos (-(32*Real.pi*L^2/sB+1))]
  let Rcap:=min (min Acap Bcap) (min R₀A R₀B)
  have hRcap:1<Rcap:=lt_min (lt_min hAcap hBcap) (lt_min hRA hRB)
  have hALow:=A.low_contains_ordinary hBA ha hsA hsBA hL0 hL
  have hZLow:=Z.low_contains_ordinary hBB hb hsB hsBB hL0 hL
  have hCA:∀i,roundInside (A.K 0 i) (A.θ 0 i) Rcap⊆MA.D 0 i:=by
    intro i
    rw[(MA.jordan 0 i).2]
    exact (GeneralMultibrot.ActualPhaseAB10.round_radius_mono ((min_le_left _ _).trans (min_le_left _ _))).trans (hALow 0 i)
  have hCB:∀i,roundInside (Z.K 0 i) (Z.θ 0 i) Rcap⊆MZ.D 0 i:=by
    intro i
    rw[(MZ.jordan 0 i).2]
    exact (GeneralMultibrot.ActualPhaseAB10.round_radius_mono ((min_le_left _ _).trans (min_le_right _ _))).trans (hZLow 0 i)
  have hSA:Pairwise (Disjoint on fun i:Fin (A.p 0)=>roundInside (A.K 0 i) (A.θ 0 i) Rcap):=
    fun i j hne=>(MA.disjoint 0 hne).mono (hCA i) (hCA j)
  have hSB:Pairwise (Disjoint on fun i:Fin (Z.p 0)=>roundInside (Z.K 0 i) (Z.θ 0 i) Rcap):=
    fun i j hne=>(MZ.disjoint 0 hne).mono (hCB i) (hCB j)
  choose HA hHA hAn hGA using (fun i=>actual_root_bounded_host_green_high_cutoff A MA i δmin)
  choose HB hHB hBn hGB using (fun i=>actual_root_bounded_host_green_high_cutoff Z MZ i δmin)
  let H:ℝ:=(∑i,HA i)+(∑i,HB i)+1
  have hSumA:0≤∑i,HA i:=Finset.sum_nonneg (fun i _=>(hHA i).le)
  have hSumB:0≤∑i,HB i:=Finset.sum_nonneg (fun i _=>(hHB i).le)
  have hMaxA(i:Fin (A.p 0)):HA i≤H:=
    (Finset.single_le_sum (fun j _=>(hHA j).le) (Finset.mem_univ i)).trans (by dsimp[H];linarith)
  have hMaxB(i:Fin (Z.p 0)):HB i≤H:=
    (Finset.single_le_sum (fun j _=>(hHB j).le) (Finset.mem_univ i)).trans (by dsimp[H];linarith)
  have hH:0<H:=by dsimp[H];linarith
  have hDA:=actual_all_round_collars_in_their_root_host A MA ha hδA hCA
  have hDB:=actual_all_round_collars_in_their_root_host Z MZ hb hδB hCB
  refine ⟨Rcap,H,hRcap,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),hH,(hAn ⟨0,A.p_pos 0⟩).trans (hMaxA _),hSA,hSB,?_,?_⟩
  · intro n i z hz
    exact (hGA _ z (hDA n i hz)).trans_le (hMaxA _)
  · intro n i z hz
    exact (hGB _ z (hDB n i hz)).trans_le (hMaxB _)

end GeneralMultibrot.ActualNormalizedFilledEnd
