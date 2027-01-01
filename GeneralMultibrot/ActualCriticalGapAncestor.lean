/-
Backtrack an actual consecutive physical ray sector through actual
analytic predecessor sheets until a sector containing the critical
value is reached. The global minimal positive angular gap prevents an
infinite backward shrinking chain. Exact endpoint iteration and length
scaling are kept throughout.
-/
module
public import GeneralMultibrot.ActualCFreeGapPullback

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualCriticalGapAncestor
set_option maxHeartbeats 2000000

/-- A c-free actual orbit gap has a genuine eventually reached
critical-value ancestor. All phase endpoint powers and exact length
multiplication are verified. The ancestor is strictly smaller whenever
the original sector misses c. -/
theorem actual_critical_gap_ancestor {d p:ℕ} (hd:2≤d) {c x:ℂ} (hc:c∈multibrotSet d)
    (hp:PeriodicPointOfPeriod d c x p) (hμ:cycleMultiplier d c x p≠0)
    {δ:ℝ} (hδ:0<δ)
    (hMin:∀i:ℕ,∀ a b:ℝ,NextGap (landingAngles d hd c (orbitPoint d c x i)) a b→b<a+1→δ≤b-a)
    {i:ℕ} {A B:ℝ} (hG:NextGap (landingAngles d hd c (orbitPoint d c x i)) A B) (hB1:B<A+1) :
    ∃ j k:ℕ,∃ C D:ℝ,NextGap (landingAngles d hd c (orbitPoint d c x j)) C D ∧ D<C+1 ∧
      c∈gapSector hd c (orbitPoint d c x j) C D ∧
      (d:ℝ)^k*(D-C)=B-A ∧ (phaseAngle C)^(d^k)=phaseAngle A ∧ (phaseAngle D)^(d^k)=phaseAngle B ∧
      (c∉gapSector hd c (orbitPoint d c x i) A B→0<k) := by
  have hdR:1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0:=zero_lt_one.trans hdR
  have hPred (i:ℕ) : criticalIter d c (orbitPoint d c x (i+p-1))=orbitPoint d c x i := by
    rw [criticalIter,←orbitPoint_succ,show (i+p-1)+1=i+p by have := hp.1; omega,orbitPoint_add,hp.2]
  have hNoncrit (i:ℕ) : orbitPoint d c x i≠0 := by
    intro he
    have he' : orbitPoint d c x (i%p)=0 := by rw [←orbitPoint_mod_period hp i];exact he
    exact hμ ((cycleMultiplier_eq_zero_iff hd c x p).2 ⟨i%p,Nat.mod_lt _ hp.1,he'⟩)
  have hAux:∀N:ℕ,∀i:ℕ,∀A B:ℝ,
      NextGap (landingAngles d hd c (orbitPoint d c x i)) A B→B<A+1→(B-A)/(d:ℝ)^N<δ→
      ∃ j k:ℕ,∃ C D:ℝ,NextGap (landingAngles d hd c (orbitPoint d c x j)) C D ∧ D<C+1 ∧
        c∈gapSector hd c (orbitPoint d c x j) C D ∧
        (d:ℝ)^k*(D-C)=B-A ∧ (phaseAngle C)^(d^k)=phaseAngle A ∧ (phaseAngle D)^(d^k)=phaseAngle B ∧
        (c∉gapSector hd c (orbitPoint d c x i) A B→0<k) := by
    intro N
    induction N with
    | zero=>
      intro i A B hG hB1 hN
      simp only [pow_zero,div_one] at hN
      exact False.elim (not_lt_of_ge (hMin i A B hG hB1) hN)
    | succ N ih=>
      intro i A B hG hB1 hN
      by_cases hcS:c∈gapSector hd c (orbitPoint d c x i) A B
      · exact ⟨i,0,A,B,hG,hB1,hcS,by simp,by simp,by simp,fun he=>False.elim (he hcS)⟩
      · let j:=i+p-1
        obtain ⟨a,b,hGa,hb1,hLen,hPhaseA,hPhaseB⟩ := cfree_sector_gap_pullback hd hc (hNoncrit j) (hPred i) hG hB1 hcS
        have hN':(b-a)/(d:ℝ)^N<δ := by rw [hLen,div_div,mul_comm,←pow_succ]; exact hN
        obtain ⟨j',k,C,D,hGC,hD1,hcC,hLen',hPhaseC,hPhaseD,_⟩ := ih j a b hGa hb1 hN'
        refine ⟨j',k+1,C,D,hGC,hD1,hcC,?_,?_,?_,fun _=>by omega⟩
        · rw [pow_succ]
          have he:=hLen'.trans hLen
          have hh := (eq_div_iff hd0.ne').1 he
          linear_combination hh
        · rw [pow_succ (d:ℕ),pow_mul,hPhaseC,hPhaseA]
        · rw [pow_succ (d:ℕ),pow_mul,hPhaseD,hPhaseB]
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_gt_atTop ((B-A)/δ)).exists
  have hN':(B-A)/(d:ℝ)^N<δ := by
    have hpow:=pow_pos hd0 N
    apply (div_lt_iff₀ hpow).2
    have he := (div_lt_iff₀ hδ).1 hN
    linarith
  exact hAux N i A B hG hB1 hN'

/-- Two actual sectors sharing c, with every characteristic-sector
orbit ray excluded from its interior, have nested angular intervals
up to exactly one integer shift. The shift is obtained from the true
positive-height exterior chart. -/
theorem actual_critical_gap_angle_contains {d:ℕ} (hd:2≤d) {c x y:ℂ} (hc:c∈multibrotSet d)
    {A B C D:ℝ} (hAB:A<B) (hB1:B<A+1) (hCD:C<D) (hD1:D<C+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hC:C∈landingAngles d hd c y) (hD:D∈landingAngles d hd c y)
    (hcU:c∈gapSector hd c x A B) (hcV:c∈gapSector hd c y C D)
    (hAvoidC:Disjoint (actualClosedRay hd c C y) (gapSector hd c x A B))
    (hAvoidD:Disjoint (actualClosedRay hd c D y) (gapSector hd c x A B))
    (hExC:∀k:ℤ,C+k∉Ioo A B) (hExD:∀k:ℤ,D+k∉Ioo A B) :
    ∃ k:ℤ,C+k≤A ∧ B≤D+k := by
  let U:=gapSector hd c x A B
  let V:=gapSector hd c y C D
  have hOff:U⊆(actualClosedRay hd c C y ∪ actualClosedRay hd c D y)ᶜ := by
    intro z hz hzcut
    rcases hzcut with h|h
    · exact Set.disjoint_left.mp hAvoidC h hz
    · exact Set.disjoint_left.mp hAvoidD h hz
  have hUsub:U⊆V := by
    have hh:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hcU hOff
    have he:=connectedComponentIn_eq hcV
    rwa [←he] at hh
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray]; exact hB
  have hCL:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 y) := by simp only [physicalStrip_eq_angle_ray]; exact hC
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 y) := by simp only [physicalStrip_eq_angle_ray]; exact hD
  obtain ⟨_,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,_,hDis,_,_,hRight⟩ := dynamical_ray_pair_two_components hd hc hCD hD1 hCL hDL
  let t:ℝ:=(A+B)/2
  let z:=physicalStrip hd c (1,t)
  have ht:t∈Ioo A B := ⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
  have hzU:z∈U := hEU ⟨(1,t),⟨one_pos,ht⟩,rfl⟩
  have hzV:z∈V := hUsub hzU
  have hzG:0<greenPotential d c z := by change 0<greenPotential d c (physicalStrip hd c (1,t));rw [physicalStrip_green hd hc one_pos];norm_num
  have hzOff:=hOff hzU
  rcases exterior_point_on_one_side hd hc hCD hD1 hCL hDL hzG hzOff with hLeft|hR
  · obtain ⟨w,hw,he⟩ := hLeft
    obtain ⟨_,k,hk⟩ := (physicalStrip_fibers hd hc hw.1 (show (0:ℝ)<(1,t).1 from one_pos)).mp he
    change t=w.2+k at hk
    have hCk:C+(k:ℝ)<t := by linarith [hw.2.1]
    have hDk:t<D+(k:ℝ) := by linarith [hw.2.2]
    refine ⟨k,?_,?_⟩
    · by_contra! h
      exact hExC k ⟨h,hCk.trans ht.2⟩
    · by_contra! h
      exact hExD k ⟨ht.1.trans hDk,h⟩
  · exact False.elim (Set.disjoint_left.mp hDis hzV (hRight hR))

end GeneralMultibrot.ActualCriticalGapAncestor
