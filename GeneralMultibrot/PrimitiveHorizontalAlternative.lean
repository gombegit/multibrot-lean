/-
SPDX-License-Identifier: Apache-2.0
Actual primitive horizontal alternative: a genuine disk-to-disk proper
path is properly homotopic to one avoiding all canonical exterior cuts,
or a genuine canonical cut has unavoidable physical intersection even
under simultaneous proper homotopies of both paths. All finite-collar,
universal-cover, free-side, same-end and separator arguments are proved
in the imported degree-independent modules.
-/
module
public import GeneralMultibrot.PrimitiveEndpointWedgeIntegration
public import GeneralMultibrot.PrimitiveActualSeparator

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveEndpointWedgeIntegration GeneralMultibrot.PrimitiveCollarLineLabels
open GeneralMultibrot.PrimitiveMarkedEndLabels GeneralMultibrot.PrimitiveNestedCollars
open GeneralMultibrot.PrimitiveFiniteCollars GeneralMultibrot.PrimitiveDiskShellCoverage
open GeneralMultibrot.PrimitiveCutCollarCapture GeneralMultibrot.PrimitiveCanonicalLiftedCuts
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.PrimitiveFreeSideAccess GeneralMultibrot.PrimitiveActualSeparator
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveSplitHorizontal
open GeneralMultibrot.PrimitiveSameEndHomotopy GeneralMultibrot.PrimitiveHorizontalGluing
open GeneralMultibrot.PrimitiveCollarMiddleHomotopy GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveFiniteCutSystem GeneralMultibrot.PrimitiveAccessExhaustion
open GeneralMultibrot.PhysicalDiskCollar GeneralMultibrot.FiniteLeafRemainder

namespace GeneralMultibrot.PrimitiveHorizontalAlternative
noncomputable section
set_option maxHeartbeats 8000000

abbrev J := unitInterval

theorem sigmoid_radialHeight (t : ℝ) : radialHeight (Real.sigmoid t)=Real.exp t := by
  have h : Real.sigmoid t=Real.exp t/(1+Real.exp t) := by
    rw [Real.sigmoid_def,Real.exp_neg]
    field_simp [Real.exp_pos t |>.ne',show 0<1+Real.exp t by positivity |>.ne']
    <;> ring
  rw [radialHeight,h]
  field_simp [Real.exp_pos t |>.ne',show 0<1+Real.exp t by positivity |>.ne']
  <;> ring

/-- Actual disjointness of components from one missed anchor. -/
theorem component_disjoint_missed {O : Set ℂ} {a b : ℂ} (ha : a∈O) (hm : a∉connectedComponentIn O b) :
    Disjoint (connectedComponentIn O a) (connectedComponentIn O b) := by
  refine disjoint_left.2 fun z hz hz'=>hm ?_
  rw [connectedComponentIn_eq hz',←connectedComponentIn_eq hz]
  exact mem_connectedComponentIn ha

theorem shell_in_closed_collar {ι : Type*} (g : ι→(ℂ≃ₜℂ)) (R : ι→ℝ) (i : ι) :
    shell (g i) (R i)⊆collarSet g R i := by
  intro z hz
  refine ⟨(g i).symm z,⟨hz.1.le,?_⟩,(g i).apply_symm_apply _⟩
  change ‖(g i).symm z‖≤1+(R i-1)
  linarith [hz.2]

/-- The full horizontal alternative for actual finite physically disjoint
marked disk phases in a true locally connected hull exterior chart.
No topological conclusion of local connectivity of a parameter set is
used. All proper homotopies permit physical endpoint motion on disks. -/
theorem actual_horizontal_alternative {ι : Type*} [Finite ι]
    (C : ι→Set ℂ) (g : ι→(ℂ≃ₜℂ))
    (hE : ∀ i,C i=g i '' closedBall 0 1) (hDisjC : ∀ i j,i≠j→Disjoint (C i) (C j))
    {T : Set ℂ} (X : ActualHullExterior T) (hT : IsCompact T) (hDT : (⋃ i,C i)⊆T)
    (hFin : (canonicalAngles X.Ψ (⋃ i,C i)).Finite)
    (hFootEach : ∀ i,∃ θ∈canonicalAngles X.Ψ (⋃ i,C i),X.Ψ (0,θ)∈C i)
    (b : C(J,ℂ)) (hb : HorizontalProper (⋃ i,C i) b) :
    (∃ b' : C(J,ℂ),HorizontalHomotopic (⋃ i,C i) b b' ∧ HorizontalProper (⋃ i,C i) b' ∧
      ∀ t : J,t≠0→t≠1→b' t∉⋃ a : canonicalAngles X.Ψ (⋃ i,C i),positiveRay X.Ψ a.val) ∨
    ∃ a∈canonicalAngles X.Ψ (⋃ i,C i),∃ v : VerticalArc (⋃ i,C i) (radialAccess X.Ψ a),
      ∀ (b' : C(J,ℂ)) (v' : HalfRay (⋃ i,C i)),HorizontalHomotopic (⋃ i,C i) b b'→v.toHalf.Homotopic v'→
      ∃ t : J,∃ u : Half,t≠0∧t≠1∧0<(u:ℝ)∧b' t=v'.path u := by
  let D := ⋃ i,C i
  let Θ := canonicalAngles X.Ψ D
  let Cut := ⋃ a : Θ,positiveRay X.Ψ a.val
  have hC (i : ι) : IsCompact (C i) := by rw [hE];exact (physical_closedDisk_full_piece (g i)).1
  have hD : IsCompact D := isCompact_iUnion hC
  have hD' : IsClosed D := hD.isClosed
  obtain ⟨P,hP,hPs⟩ := actual_disk_union_cover C g hE hDisjC (⟨X.Ψ (1,0),fun h=>X.strip.out _ _ one_pos (hDT h)⟩)
  obtain ⟨R,hR,hOuter⟩ := actual_disjoint_outer_disks C g hC hDisjC hE
  obtain ⟨r,δ,hδ,foot,hr,hLow,hCapture⟩ := actual_nested_cut_capture C g R hR hE hOuter X hDT hFin
  let ROpen := ⋃ i,outerOpen g R i
  let rOpen := ⋃ i,outerOpen g r i
  have hr1 : ∀ i,1<r i := fun i=>(hr i).1
  have hrle : ∀ i,1<r i∧r i≤R i := fun i=>⟨(hr i).1,(hr i).2.le⟩
  have hInnerDisj := inner_outer_disjoint C g R r hR hr hE hOuter
  obtain ⟨e,hLift,hLift0,hDisj,hLF,hUnion⟩ := actual_canonical_lifted_cuts X hDT hD' hFin P hP
  obtain ⟨L,hL,hLP⟩ := initial_horizontal_lift hP hPs b hb
  obtain ⟨i,hi⟩ := mem_iUnion.1 hb.1
  obtain ⟨j,hj⟩ := mem_iUnion.1 hb.2.1
  obtain ⟨lo,hlo⟩ := initial_lower_neighborhood b (outerOpen_open g r i) (base_disk_subset_open C g r hr1 hE hInnerDisj i hi)
  obtain ⟨hiT,hhiT⟩ := initial_upper_neighborhood b (outerOpen_open g r j) (base_disk_subset_open C g r hr1 hE hInnerDisj j hj)
  let m := min lo 0-1
  let n := max hiT 0+1
  have hmlo : m≤lo := by dsimp [m];linarith [min_le_left lo 0]
  have hnhi : hiT≤n := by dsimp [n];linarith [le_max_left hiT 0]
  have hmn : m≤n := by dsimp [m,n];linarith [min_le_right lo 0,le_max_right hiT 0]
  have hLower (t : ℝ) (ht : t≤m) : L t∈LiftShell C g P r i := by
    change (P (L t):ℂ)∈shell (g i) (r i)
    rw [hLP,←outerOpen_diff_eq_shell C g r hr1 hE hInnerDisj i]
    exact ⟨hlo t (ht.trans hmlo),hb.2.2 _ (ne_of_gt (unitInterval.sigmoid_pos _)) (ne_of_lt (unitInterval.sigmoid_lt_one _))⟩
  have hUpper (t : ℝ) (ht : t≥n) : L t∈LiftShell C g P r j := by
    change (P (L t):ℂ)∈shell (g j) (r j)
    rw [hLP,←outerOpen_diff_eq_shell C g r hr1 hE hInnerDisj j]
    exact ⟨hhiT t (hnhi.trans ht),hb.2.2 _ (ne_of_gt (unitInterval.sigmoid_pos _)) (ne_of_lt (unitInterval.sigmoid_lt_one _))⟩
  let A := connectedComponentIn (LiftShell C g P r i) (L m)
  let B := connectedComponentIn (LiftShell C g P r j) (L n)
  have hmA : L m∈A := mem_connectedComponentIn (hLower m le_rfl)
  have hnB : L n∈B := mem_connectedComponentIn (hUpper n le_rfl)
  have hLA : ∀ t≤m,L t∈A := tail_lower_component hL hLower
  have hLB : ∀ t≥n,L t∈B := tail_upper_component hL hUpper
  have hAopen : IsOpen A := (liftShell_open C g R hR hE hOuter P hP r i).connectedComponentIn
  have hBopen : IsOpen B := (liftShell_open C g R hR hE hOuter P hP r j).connectedComponentIn
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hBc : IsPreconnected B := isPreconnected_connectedComponentIn
  by_cases hInd : ∀ a,((A∩positive e a).Nonempty∧(B∩positive e a).Nonempty)∨((A∩negative e a).Nonempty∧(B∩negative e a).Nonempty)
  · obtain ⟨U,hU,hUc,hUS,⟨x,hxA,hxU⟩,⟨y,hyB,hyU⟩⟩ := actual_simultaneous_line_avoidance e hLF hDisj
      hAopen hAc ⟨L m,hmA⟩ hBopen hBc ⟨L n,hnB⟩ hInd
    have hUF : U⊆connectedComponentIn (Free e) x := hUc.subset_connectedComponentIn hxU hUS
    have hMeetA : (A∩connectedComponentIn (Free e) x).Nonempty := ⟨x,hxA,hUF hxU⟩
    have hMeetB : (B∩connectedComponentIn (Free e) x).Nonempty := ⟨y,hyB,hUF hyU⟩
    obtain ⟨l,hl,hlN,hlCut,w₀,hw₀F,hw₀Outer,hw₀P⟩ := actual_endpoint_wedge C g R r hR hr hE hOuter
      X hT.isClosed hDT hFin hFootEach hδ foot hLow hCapture P hP e hLift hDisj hLF hUnion (hLower m le_rfl) hMeetA
    obtain ⟨r₀,hr₀,hr₀N,hr₀Cut,w₁,hw₁F,hw₁Outer,hw₁P⟩ := actual_endpoint_wedge C g R r hR hr hE hOuter
      X hT.isClosed hDT hFin hFootEach hδ foot hLow hCapture P hP e hLift hDisj hLF hUnion (hUpper n le_rfl) hMeetB
    let rPath := reversePath r₀
    have hrPath : RightProper D rPath := reverseLeft_right (G:=constantFamily r₀) (fun _=>hr₀) 0
    have hrPathN : ∀ t,rPath t∈collarSet g R j := fun t=>hr₀N (reverse t)
    obtain ⟨γ,hγ⟩ := joined_in_open_component (free_open e hLF) hw₀F hw₁F
    let a' : C(J,ℂ) := ⟨γ,γ.continuous⟩
    let π : C(ℂ,ℂ) := ⟨fun z=>(P z:ℂ),continuous_subtype_val.comp hP.continuous⟩
    let mid := π.comp a'
    have hLM : l 1=mid 0 := by change l 1=(P (γ 0):ℂ);rw [γ.source,hw₀P]
    have hMR : mid 1=rPath 0 := by change (P (γ 1):ℂ)=r₀ (reverse 0);rw [γ.target,hw₁P,reverse_zero]
    let b' := assemble l mid rPath hLM hMR
    have hmid : ∀ t,mid t∉D := fun t=>(P (γ t)).property
    have hb' : HorizontalProper D b' := assemble_proper hLM hMR hl hmid hrPath
    have hlUnion : LeftProper (D∪Cut) l := ⟨Or.inl hl.1,fun t ht h=>h.elim (hl.2 t ht) (hlCut t ht)⟩
    have hrUnion0 : LeftProper (D∪Cut) r₀ := ⟨Or.inl hr₀.1,fun t ht h=>h.elim (hr₀.2 t ht) (hr₀Cut t ht)⟩
    have hrUnion : RightProper (D∪Cut) rPath := reverseLeft_right (G:=constantFamily r₀) (fun _=>hrUnion0) 0
    have hmidUnion (t : J) : mid t∉D∪Cut := by
      intro h
      rcases h with h|h
      · exact hmid t h
      · have h' : γ t∈(fun z=>(P z:ℂ)) ⁻¹' Cut := h
        exact hγ t (hUnion.symm ▸ h')
    have hb'Free := assemble_proper hLM hMR hlUnion hmidUnion hrUnion
    have hu : 0<unitInterval.sigmoid m := unitInterval.sigmoid_pos _
    have hv : unitInterval.sigmoid n<1 := unitInterval.sigmoid_lt_one _
    have huv : unitInterval.sigmoid m≤unitInterval.sigmoid n := unitInterval.sigmoid_monotone hmn
    let u := unitInterval.sigmoid m
    let v := unitInterval.sigmoid n
    let lOld := truncate b 0 u
    let mOld := truncate b u v
    let rOld := truncate b v 1
    let aOld := truncationLift L hL hmn
    have haOld := truncationLift_projection hL hLP hmn
    have haOld0 : aOld 0=L m := truncationLift_zero L hL hmn
    have haOld1 : aOld 1=L n := truncationLift_one L hL hmn
    obtain ⟨collar₀⟩ := physical_collars_at_radius C g R hR hE hOuter i
    obtain ⟨collar₁⟩ := physical_collars_at_radius C g R hR hE hOuter j
    have hlOldN : ∀ t,lOld t∈collarSet g R i := lower_truncation_closed collar₀.closed_collar b (fun t ht=>
      shell_in_closed_collar g R i (shell_mono (g i) (hr i).2.le (by rw [←hLP];exact hLower t ht)))
    have hrOldN : ∀ t,rOld t∈collarSet g R j := upper_truncation_closed collar₁.closed_collar b (fun t ht=>
      shell_in_closed_collar g R j (shell_mono (g j) (hr j).2.le (by rw [←hLP];exact hUpper t ht)))
    have hmR : L m∈LiftShell C g P R i := preimage_mono (shell_mono (g i) (hr i).2.le) (hLower m le_rfl)
    have hnR : L n∈LiftShell C g P R j := preimage_mono (shell_mono (g j) (hr j).2.le) (hUpper n le_rfl)
    rw [outer_component_eq C g R hR hE hOuter P hP hmR] at hw₀Outer
    rw [outer_component_eq C g R hR hE hOuter P hP hnR] at hw₁Outer
    obtain ⟨p,hp⟩ := joined_in_open_component (liftShell_open C g R hR hE hOuter P hP R i) (mem_connectedComponentIn hmR) hw₀Outer
    obtain ⟨q,hq⟩ := joined_in_open_component (liftShell_open C g R hR hE hOuter P hP R j) (mem_connectedComponentIn hnR) hw₁Outer
    let p' : C(J,ℂ) := ⟨p,p.continuous⟩
    let q' : C(J,ℂ) := ⟨q,q.continuous⟩
    have hpN (t : J) : (P (p' t):ℂ)∈collarSet g R i := shell_in_closed_collar g R i (hp t)
    have hqN (t : J) : (P (q' t):ℂ)∈collarSet g R j := shell_in_closed_collar g R j (hq t)
    have hMid := actual_same_end_homotopy collar₀ collar₁ P hP.continuous lOld mOld rOld l mid rPath
      ((truncate_one b 0 u).trans (truncate_zero b u v).symm) ((truncate_one b u v).trans (truncate_zero b v 1).symm) hLM hMR
      (truncate_left_proper hb hu (huv.trans_lt hv)) (truncate_right_proper hb (hu.trans_le huv) hv) hl hrPath
      hlOldN hrOldN hlN hrPathN aOld a' p' q' haOld (fun _=>rfl)
      (p.source.trans haOld0.symm) (p.target.trans γ.source.symm) (q.source.trans haOld1.symm) (q.target.trans γ.target.symm) hpN hqN
    have hFirst := original_to_truncates hb hu huv hv
    exact Or.inl ⟨b',horizontal_trans hFirst hMid,hb',fun t ht₀ ht₁ h=>hb'Free.2.2 t ht₀ ht₁ (Or.inr h)⟩
  · obtain ⟨a,haNo⟩ := not_forall.1 hInd
    obtain ⟨hAmiss,hBmiss,hSides⟩ := no_common_side e a hAopen hAc ⟨L m,hmA⟩ hBopen hBc ⟨L n,hnB⟩ haNo
    obtain ⟨v,hvAway,hvRange⟩ := canonical_vertical_ray X hD' hDT a.1.property
    refine Or.inr ⟨a.1.val,a.1.property,v,?_⟩
    intro b' v' hHorizontal hVertical
    let O := GlobalOuter C g r P
    have haA : A=connectedComponentIn O (L m) := (outer_component_eq C g r hr1 hE hInnerDisj P hP (hLower m le_rfl)).symm
    have hbB : B=connectedComponentIn O (L n) := (outer_component_eq C g r hr1 hE hInnerDisj P hP (hUpper n le_rfl)).symm
    have hmO : L m∈O := by change L m∈GlobalOuter C g r P;rw [globalOuter_eq C g r hr1 hE hInnerDisj P];exact mem_iUnion.2 ⟨i,hLower m le_rfl⟩
    have hnO : L n∈O := by change L n∈GlobalOuter C g r P;rw [globalOuter_eq C g r hr1 hE hInnerDisj P];exact mem_iUnion.2 ⟨j,hUpper n le_rfl⟩
    obtain ⟨ε,hε,hεLow⟩ := actual_ray_low_inner_shell C g R r hR hr hE hOuter X hDT (hLow a.1).1
    let c := Real.log ε
    let z := e a (c:ℂ)
    have heLow (t : ℝ) (ht : t≤c) : e a (t:ℂ)∈O := by
      change e a (t:ℂ)∈GlobalOuter C g r P
      rw [globalOuter_eq C g r hr1 hE hInnerDisj P]
      apply mem_iUnion.2
      refine ⟨foot a.1,?_⟩
      change (P (e a (t:ℂ)):ℂ)∈shell (g (foot a.1)) (r (foot a.1))
      rw [hLift]
      exact hεLow _ ⟨Real.exp_pos t,by have h := Real.exp_le_exp.2 ht;change Real.exp t≤Real.exp (Real.log ε) at h;rwa [Real.exp_log hε] at h⟩
    have hzO : z∈O := heLow c le_rfl
    let C₀ := connectedComponentIn O z
    have hC₀ : ∀ t≤c,e a (t:ℂ)∈C₀ := tail_lower_component ((e a).continuous.comp continuous_ofReal) heLow
    have hzLine : z∈line e a := by simp [z,line]
    have hzNoA : z∉A := fun h=>disjoint_left.1 hAmiss h hzLine
    have hzNoB : z∉B := fun h=>disjoint_left.1 hBmiss h hzLine
    have hCA : Disjoint C₀ A := haA.symm ▸ component_disjoint_missed hzO (haA ▸ hzNoA)
    have hCB : Disjoint C₀ B := hbB.symm ▸ component_disjoint_missed hzO (hbB ▸ hzNoB)
    have hNopen : IsOpen rOpen := isOpen_iUnion (outerOpen_open g r)
    have hDN : D⊆rOpen := by
      intro w hw
      obtain ⟨k,hk⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨k,base_disk_subset_open C g r hr1 hE hInnerDisj k hk⟩
    have heP (t : ℝ) : (P (e a (t:ℂ)):ℂ)=v.toHalf.path (sigmoidHalf t) := by
      rw [hLift]
      change X.Ψ (Real.exp t,a.1.val)=X.Ψ (radialHeight (Real.sigmoid t),a.1.val)
      rw [sigmoid_radialHeight]
    have hA' : ∃ x∈O,A=connectedComponentIn O x := ⟨L m,hmO,haA⟩
    have hB' : ∃ x∈O,B=connectedComponentIn O x := ⟨L n,hnO,hbB⟩
    have hC' : ∃ x∈O,C₀=connectedComponentIn O x := ⟨z,hzO,rfl⟩
    rcases hSides with ⟨hAneg,hBpos⟩|⟨hApos,hBneg⟩
    · exact actual_separator_blocks hD P hP (e a) hNopen hDN hA' hB' hC' hCA hCB hAneg hBpos hL hLP ⟨m,hLA⟩ ⟨n,hLB⟩
        heP ⟨c,hC₀⟩ hHorizontal hVertical
    · let k := Complex.conjCLE.toHomeomorph.trans (e a)
      have hk (t : ℝ) : k (t:ℂ)=e a (t:ℂ) := by simp [k]
      have hks (z : ℂ) : (k.symm z).im= -((e a).symm z).im := by
        change (starRingEnd ℂ ((e a).symm z)).im= -((e a).symm z).im
        exact Complex.conj_im _
      have hAneg (z : ℂ) (hz : z∈A) : (k.symm z).im<0 := by rw [hks];exact neg_neg_of_pos (hApos hz)
      have hBpos (z : ℂ) (hz : z∈B) : 0<(k.symm z).im := by rw [hks];exact neg_pos_of_neg (hBneg hz)
      exact actual_separator_blocks hD P hP k hNopen hDN hA' hB' hC' hCA hCB hAneg hBpos hL hLP ⟨m,hLA⟩ ⟨n,hLB⟩
        (fun t=>by rw [hk];exact heP t) ⟨c,fun t ht=>by rw [hk];exact hC₀ t ht⟩ hHorizontal hVertical

end
end GeneralMultibrot.PrimitiveHorizontalAlternative
