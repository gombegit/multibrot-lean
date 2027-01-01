/- Actual complete finite measurable route partition of one physical
harmonic annular crossing family, with exact mass/width sum. No
assumed route count, connectivity or transverse convexity. -/
module
public import GeneralMultibrot.ActualFullHarmonicRoutePartition

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped Classical Finset ENNReal Real
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualLevelBoundaryRim
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualPlanarHarmonicSys GeneralMultibrot.ActualMeasurableFirstHitLabels
open GeneralMultibrot.ActualMeasurableHittingTime GeneralMultibrot.ActualRimRouteClassMeasurable
open GeneralMultibrot.ActualPlanarMarkedRouteCount GeneralMultibrot.ActualFullHarmonicRoutePartition
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ParametricWidth
open GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualPlanarMeasuredRouteCells
set_option maxHeartbeats 10000000

abbrev Λ:=Ico (0:ℝ) 1

def physicalAngles (S:Set Λ):Set ℝ:=Subtype.val '' (S∩{x:Λ|0<(x:ℝ)})

theorem physicalAngles_measurable (S:Set Λ) (hS:MeasurableSet S):MeasurableSet (physicalAngles S):=
  (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.2
    (hS.inter (measurableSet_lt measurable_const measurable_subtype_coe))

theorem physicalAngles_open (S:Set Λ):physicalAngles S⊆Ioo 0 1:=by
  rintro _ ⟨x,hx,rfl⟩;exact ⟨hx.2,x.2.2⟩

theorem physicalAngles_disjoint {S T:Set Λ} (h:Disjoint S T):Disjoint (physicalAngles S) (physicalAngles T):=by
  apply disjoint_left.2
  rintro y ⟨x,hx,rfl⟩ ⟨x',hx',he⟩
  have hEq:x'=x:=Subtype.ext he
  exact disjoint_left.1 h hx.1 (hEq ▸ hx'.1)

/-- Widths of the true physical selected route families add exactly
to the whole canonical annular width. The seam is excluded, of zero
transverse mass. -/
theorem actual_partition_width_sum {U K:Set ℂ} (C:RingCoordinates U K)
    (P:Finset (Set Λ)) (hMeas:∀S∈P,MeasurableSet S)
    (hPair:∀S∈P,∀T∈P,S≠T→Disjoint S T) (hCover:⋃S∈P,S=univ):
    ∑S∈P,width volume (measuredLeaves C (physicalAngles S))=(ENNReal.ofReal C.h)⁻¹:=by
  have hUn:⋃S∈P,physicalAngles S=Ioo (0:ℝ) 1:=by
    refine subset_antisymm (iUnion₂_subset fun S _=>physicalAngles_open S) ?_
    intro x hx
    let y:Λ:=⟨x,⟨hx.1.le,hx.2⟩⟩
    have hy:y∈⋃S∈P,S:=hCover ▸ mem_univ y
    obtain ⟨S,hSP,hSy⟩:=mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨S,hSP,y,⟨hSy,hx.1⟩,rfl⟩
  have hSum:∑S∈P,volume (physicalAngles S)=1:=by
    rw [←measure_biUnion_finset (fun S hS T hT hne=>physicalAngles_disjoint (hPair S hS T hT hne))
      (fun S hS=>physicalAngles_measurable S (hMeas S hS)),hUn,Real.volume_Ioo];norm_num
  calc
    _=∑S∈P,(ENNReal.ofReal C.h)⁻¹*volume (physicalAngles S):=Finset.sum_congr rfl (fun S hS=>actual_measured_annular_width C _ (physicalAngles_open S) (physicalAngles_measurable S (hMeas S hS)))
    _=(ENNReal.ofReal C.h)⁻¹*∑S∈P,volume (physicalAngles S):=(Finset.mul_sum _ _ _).symm
    _=_:=by rw [hSum,mul_one]

/-- Actual analytic-level outer disk and inner disks produce the
entire genuine marked route partition of an arbitrary fixed target
annulus, with quantitative finite count and exact physical width.
All hypotheses are actual geometric domains, not route codes. -/
theorem actual_planar_measured_route_cells {ι:Type} [Fintype ι] {V:Set ℂ} {K:ι→Set ℂ}
    (D0:LevelDisk V) (D:∀i,LevelDisk (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (j:ι) (C:RingCoordinates V (closure (K j))) :
    let A:=planarArch D0.jordan (fun i=>(D i).jordan) hNest hDis
    let s:=Fintype.card (Option ι)
    let r:=Nat.card ι
    let b:=s+s+s*s*(3*r+3)
    ∃F:ℂ→ℂ,ContinuousOn F (closedStrip C.h)∧EqOn F (fun z=>C.P (Complex.I*z)) (verticalStrip C.h)∧
      ∃Z:Sys A Λ,∃B:Rim A,∃κ:∀I,B.Cir I,∃P:Finset (Set Λ),
      (∀I,Subsingleton (B.Cir I))∧
      (∀x t,Z.γ x t=closedLeaf F C.h x t)∧(∀x,Z.dom x=Icc 0 C.h)∧
      (∀x,Z.v x 0=some none)∧(∀x,Z.v x (Z.len x)=some (some j))∧
      (∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=C.h)∧
      (∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))∧
      (∀x n,n<Z.len x→Z.v x n≠some (some j))∧
      (∀x n,n+1<Z.len x→∃J,Z.v x (n+1)=some J∧MapsTo (Z.γ x) (Icc (Z.d x n) (Z.c x (n+1))) (A.isle J))∧
      P.card≤(s+1)*s^s*(b*b)^s∧
      (∀S∈P,S.Nonempty∧MeasurableSet S∧∃k:ℕ,1≤k∧k≤s∧∃I:Fin k→Option ι,∃Q:Fin k→Set Λ×Set Λ,S=routeCell Z B k I Q)∧
      (∀S∈P,∀T∈P,S≠T→Disjoint S T)∧(⋃S∈P,S=univ)∧
      (∑S∈P,width volume (measuredLeaves C (physicalAngles S))=(ENNReal.ofReal C.h)⁻¹):=by
  classical
  let A:=planarArch D0.jordan (fun i=>(D i).jordan) hNest hDis
  obtain ⟨F,hFc,hFE,Z,hγ,hDom,hR,hJ,hEnds,hWalk,hNo,hPass,hLabels,hHits,hIt⟩:=actual_planar_harmonic_measurable_itineraries D0.jordan D hNest hDis j C
  obtain ⟨B,hB⟩:=actual_planar_level_rim D0 D hNest hDis
  let κ(I:Option ι):B.Cir I:=(hB I).symm ▸ PUnit.unit
  have hκ(I:Option ι):Subsingleton (B.Cir I):=by rw [hB I];infer_instance
  have hSt:Measurable Z.st:=by
    have he:Z.st=(fun x:Λ=>closedLeaf F C.h x 0):=funext fun x=>by
      change Z.γ x (Z.c x 0)=closedLeaf F C.h x 0
      rw [(hEnds x).1,hγ]
    rw [he]
    let t0 : ↥(Icc (0:ℝ) C.h) := ⟨0,⟨le_rfl,C.chart.af.h_pos.le⟩⟩
    have hComp:Continuous (fun x:Λ=>(x,t0)):=continuous_id.prodMk continuous_const
    have hC:Continuous (fun x:Λ=>closedLeaf F C.h x 0):=(closed_leaf_joint_continuous hFc).comp hComp
    exact hC.measurable
  have hRing(x:Λ):Z.st x∈range (B.ring none (κ none)).c:=by
    obtain ⟨I,hI,hMem⟩:=(hWalk x).mem_c 0 (hWalk x).pos
    have hEq:I=none:=Option.some.inj (hI.symm.trans (hR x))
    subst I
    obtain ⟨κ',u,hu,he⟩:=B.cover none _ hMem (actual_walk_segment_endpoints (hWalk x) (hWalk x).pos).1
    refine ⟨u,?_⟩
    simpa [Sys.st,(hκ none).allEq κ' (κ none)] using he.symm
  have hRank(T:Set (Option ι))(hT:none∉T):Gen (Nat.card ι) ↥(A.S T):=actual_planar_arch_rank D0.jordan (fun i=>(D i).jordan) hNest hDis hT
  obtain ⟨P,hCard,hMeas,hDisj,hCover⟩:=actual_full_route_partition Z B κ hκ (by simp) hR hJ hSt hRing hRank hIt
  have hFin := Set.finite_of_encard_le_coe hCard
  let P':Finset (Set Λ):=hFin.toFinset
  have hPc:(↑P':Set (Set Λ))=P:=hFin.coe_toFinset
  have hPCard:P'.card≤(Fintype.card (Option ι)+1)*(Fintype.card (Option ι))^(Fintype.card (Option ι))*
      ((Fintype.card (Option ι)+Fintype.card (Option ι)+Fintype.card (Option ι)*Fintype.card (Option ι)*(3*Nat.card ι+3))*
       (Fintype.card (Option ι)+Fintype.card (Option ι)+Fintype.card (Option ι)*Fintype.card (Option ι)*(3*Nat.card ι+3)))^(Fintype.card (Option ι)):=by
    rw [hFin.encard_eq_coe_toFinset_card] at hCard
    exact_mod_cast hCard
  have hPD(S:Set Λ)(hS:S∈P')(T:Set Λ)(hT:T∈P')(hne:S≠T):Disjoint S T:=hDisj (hPc ▸ hS) (hPc ▸ hT) hne
  have hCov:⋃S∈P',S=univ:=by
    have he:⋃S∈P',S=⋃₀ P:=by
      ext x;constructor
      · intro hx;obtain ⟨S,hS,hx⟩:=mem_iUnion₂.1 hx;exact mem_sUnion.2 ⟨S,hPc ▸ hS,hx⟩
      · intro hx;obtain ⟨S,hS,hx⟩:=mem_sUnion.1 hx;exact mem_iUnion₂.2 ⟨S,(show S∈(↑P':Set (Set Λ)) from hPc.symm ▸ hS),hx⟩
    exact he.trans hCover
  have hMW:=actual_partition_width_sum C P' (fun S hS=>(hMeas S (hPc ▸ hS)).2.1) hPD hCov
  exact ⟨F,hFc,hFE,Z,B,κ,P',hκ,hγ,hDom,hR,hJ,hEnds,hWalk,hNo,hPass,hPCard,
    fun S hS=>hMeas S (hPc ▸ hS),hPD,hCov,hMW⟩

end GeneralMultibrot.ActualPlanarMeasuredRouteCells
