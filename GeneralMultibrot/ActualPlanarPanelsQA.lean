/- Complete true planar QA geometry instantiation using one actual
harmonic panel per physical target island. Literal wide marked route
cores, true terminal supports and actual collar crossings instantiate
the metric selected-terminal QA theorem. -/
module
public import GeneralMultibrot.ActualPlanarRetainedMass
public import GeneralMultibrot.ActualPlanarTerminalCollar
public import GeneralMultibrot.ActualPanelTerminalSeparation
public import GeneralMultibrot.ActualSelectedTerminalsQA

@[expose] public section
noncomputable section
open Set MeasureTheory Function Complex
open scoped ENNReal BigOperators Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualPlanarMeasuredRouteCells
open GeneralMultibrot.ActualPlanarHarmonicPanels GeneralMultibrot.ActualPlanarRetainedMass
open GeneralMultibrot.ActualPlanarTerminalCollar GeneralMultibrot.ActualPanelTerminalSeparation
open GeneralMultibrot.ActualBufferedRouteOverlap
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualHarmonicQuantileBuffers
open GeneralMultibrot.ActualTerminalSupportPlane (terminalSupport terminalFamily actual_terminal_support_measurable actual_terminal_family_supported actual_same_system_terminal_disjoint)
open GeneralMultibrot.ActualTerminalPhysicalWidth GeneralMultibrot.ActualSelectedTerminalsQA
open GeneralMultibrot.ActualPhysicalAnnularWidth GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualMeasuredVerticalWidth
namespace GeneralMultibrot.ActualPlanarPanelsQA
set_option maxHeartbeats 16000000

/-- Actual physical planar harmonic archipelago inequality, with
explicit uniform wide-mass threshold. Every path family is the true
measured/selected harmonic family or genuine smooth annular crossing
family, not an arbitrarily assigned width. -/
theorem actual_planar_harmonic_panel_QA {ι:Type} [Fintype ι] [Nonempty ι]
    {V W:Set ℂ} {K O:ι→ Set ℂ}
    (D0:LevelDisk V) (DK:∀i,LevelDisk (K i)) (DO:∀i,LevelDisk (O i))
    (hW:TauCeti.IsJordanDomain W) (hWV:closure W⊆V)
    (hKO:∀i,closure (K i)⊆O i) (hOW:∀i,closure (O i)⊆W)
    (hOD:Pairwise (fun i j=>Disjoint (closure (O i)) (closure (O j))))
    (C:∀j:ι,RingCoordinates V (closure (K j)))
    (CW:RingCoordinates V (closure W))
    (CO:∀j:ι,RingCoordinates (O j) (closure (K j)))
    (hLarge:72*(Fintype.card ι:ℝ)*routeBound (Fintype.card ι)≤∑j:ι,(C j).h⁻¹):
    (∑j:ι,(C j).h⁻¹)^2≤2*CW.h⁻¹*∑j:ι,(CO j).h⁻¹:=by
  classical
  have hOV(i:ι):O i⊆V:=(subset_closure.trans (hOW i)).trans (subset_closure.trans hWV)
  have hNest(i:ι):closure (K i)⊆V:=(hKO i).trans (hOV i)
  have hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))):=fun i j hne=>
    (hOD hne).mono ((hKO i).trans subset_closure) ((hKO j).trans subset_closure)
  let A:=planarArch D0.jordan (fun i=>(DK i).jordan) hNest hDis
  let P(j:ι):Panel (C j) A j:=Classical.choice (actual_panel_exists D0 DK hNest hDis j (C j))
  let Rows:=Active C P
  let Y:ℝ:=∑j:ι,(C j).h⁻¹
  have hY:0<Y:=Finset.sum_pos (fun j _=>inv_pos.mpr (C j).chart.af.h_pos) Finset.univ_nonempty
  have hRet:=actual_retained_row_sum C P hLarge
  have hNon:Nonempty Rows:=by
    by_contra hn
    haveI:IsEmpty Rows:=not_nonempty_iff.mp hn
    have he:(∑r:Rows,(rowWidth C P r-12))=0:=by simp
    rw [he] at hRet
    linarith
  letI:Nonempty Rows:=hNon
  let target(r:Rows):ι:=r.1.1
  have hData(r:Rows):∃E:BufferedCell (P (target r)).Z (P (target r)).B (C (target r)) none (some (target r)),
      E.core⊆r.1.2∧(∀x∈E.core,0<(x:ℝ))∧
      (width volume (measuredLeaves (C (target r)) (physicalAngles E.core))).toReal=rowWidth C P r-12:=
    actual_panel_buffered_cell (P (target r)) r.1.2.2 r.2
  choose E hSub hSeam hWidth using hData
  let k(r:Rows):ℕ:=(E r).k
  obtain ⟨rmax,_,hMax⟩:=Finset.univ.exists_max_image k Finset.univ_nonempty
  let m:=k rmax
  have hm:0<m:=(E rmax).pos
  have hk(r:Rows):1≤k r∧k r≤m:=⟨(E r).pos,hMax r (Finset.mem_univ r)⟩
  let T:=Σ r:Rows,Fin (k r)
  let G(r:Rows):Set (Curve Ipar ℂ):=measuredLeaves (C (target r)) (physicalAngles (E r).core)
  let Γ(x:T):Set (Curve Ipar ℂ):=terminalFamily (P (target x.1)).Z (C (target x.1)) (E x.1).core (x.2.val+1)
  let S(x:T):Set ℂ:=terminalSupport (P (target x.1)).Z (E x.1).core (x.2.val+1)
  have hCore(r:Rows):0<(width volume (G r)).toReal:=by rw [show (width volume (G r)).toReal=rowWidth C P r-12 from hWidth r];exact sub_pos.mpr r.2
  have hCoreNon(r:Rows):(E r).core.Nonempty:=by
    by_contra! hNo
    have H:=actual_annular_measure_real_width (C (target r)) (physicalAngles (E r).core)
      (physicalAngles_open _) (physicalAngles_measurable _ (E r).core_meas)
    have hPos:=hCore r
    change 0<(width volume (measuredLeaves (C (target r)) (physicalAngles (E r).core))).toReal at hPos
    rw [H.2,hNo] at hPos
    simp [physicalAngles] at hPos
  have hHit(x:T)(f:Λ)(hf:f∈(E x.1).core):(P (target x.1)).Z.Hits f (x.2.val+1):=
    ((E x.1).core_mem hf).1.1.mono x.2.isLt
  have hLabel(x:T)(f:Λ)(hf:f∈(E x.1).core):
      (P (target x.1)).Z.v f ((P (target x.1)).Z.M f (x.2.val+1))=some ((E x.1).I x.2):=by
    have H:=bufferedCell_label (E x.1) ((E x.1).core_mem hf) (show 1≤x.2.val+1 by omega) x.2.isLt
    exact H
  have hRoofEx(x:T):∃j:ι,(E x.1).I x.2=some j:=by
    obtain ⟨f,hf⟩:=hCoreNon x.1
    obtain ⟨j,hj⟩:=actual_planar_first_hit_inner D0.jordan (fun i=>(DK i).jordan) hNest hDis (P (target x.1)).Z f
      ((P (target x.1)).start f) (show 1≤x.2.val+1 by omega) (hHit x f hf)
    exact ⟨j,Option.some.inj ((hLabel x f hf).symm.trans hj)⟩
  choose roof hRoof using hRoofEx
  have hLabel'(x:T)(f:Λ)(hf:f∈(E x.1).core):
      (P (target x.1)).Z.v f ((P (target x.1)).Z.M f (x.2.val+1))=some (some (roof x)):=
    (hLabel x f hf).trans (congrArg some (hRoof x))
  have hSm(x:T):MeasurableSet (S x):=
    actual_terminal_support_measurable (P (target x.1)).Z (C (target x.1)) (P (target x.1)).Fc (P (target x.1)).FE
      (P (target x.1)).gamma (P (target x.1)).walk (P (target x.1)).ends
      (E x.1).core (E x.1).core_meas (hSeam x.1) (show 1≤x.2.val+1 by omega) (some (roof x)) (hHit x) (hLabel' x)
  have hS(x:T):∀γ∈Γ x,∀t,γ.path t∈S x:=
    fun γ hγ t=>actual_terminal_family_supported (P (target x.1)).Z (C (target x.1)) (P (target x.1)).FE
      (P (target x.1)).gamma (P (target x.1)).dom (fun f=>((P (target x.1)).ends f).1)
      (E x.1).core (show 1≤x.2.val+1 by omega) (hHit x) hγ t
  have hOver(x:T):∀g∈G x.1,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Γ x,length δ ρ≤length g ρ:=
    fun g hg ρ hρ=>actual_full_measured_leaf_overflows_terminal (P (target x.1)).Z (C (target x.1)) (P (target x.1)).FE
      (P (target x.1)).gamma (P (target x.1)).dom (fun f=>((P (target x.1)).ends f).1)
      (E x.1).core (show 1≤x.2.val+1 by omega) (hHit x) hg hρ
  have hDifferent(r s:Rows)(he:target r=target s)(hne:r≠s):Disjoint (E r).core (E s).core:=by
    have hNE:(r.1.2:Set Λ)≠(s.1.2:Set Λ):=by
      intro e
      apply hne
      apply Subtype.ext
      apply Sigma.ext he
      rcases r with ⟨⟨j,a⟩,ha⟩
      rcases s with ⟨⟨j',b⟩,hb⟩
      change j=j' at he
      subst j'
      exact heq_of_eq (Subtype.ext e)
    have hsP:(s.1.2:Set Λ)∈(P (target r)).P:=by rw [he];exact s.1.2.2
    have hD:Disjoint (r.1.2:Set Λ) (s.1.2:Set Λ):=(P (target r)).pairwise _ r.1.2.2 _ hsP hNE
    exact hD.mono (hSub r) (hSub s)
  have hGeom(x y:T)(hEither:roof x=roof y∨(x.2.val=0∧y.2.val=0))
      (hOvl:(S x∩S y).Nonempty):
      x.2.val=y.2.val∧roof x=roof y∧(k x.1=k y.1→ x=y):=by
    have hEither':(E x.1).I ⟨x.2.val+1-1,by simpa [k] using x.2.isLt⟩=(E y.1).I ⟨y.2.val+1-1,by simpa [k] using y.2.isLt⟩∨
        (x.2.val+1=1∧y.2.val+1=1):=by
      rcases hEither with he|⟨hx,hy⟩
      · left
        simpa using (hRoof x).trans ((congrArg some he).trans (hRoof y).symm)
      · right;omega
    obtain ⟨hij,hI,hR⟩:=actual_panel_terminal_support_match D0.jordan DK hNest hDis C P target E hDifferent
      (show 1≤x.2.val+1 by omega) x.2.isLt (show 1≤y.2.val+1 by omega) y.2.isLt hEither' hOvl
    have hIJ:x.2.val=y.2.val:=by omega
    have hI':(E x.1).I x.2=(E y.1).I y.2:=by simpa using hI
    have hRoofEq:roof x=roof y:=Option.some.inj ((hRoof x).symm.trans (hI'.trans (hRoof y)))
    refine ⟨hIJ,hRoofEq,?_⟩
    intro he
    have hr:x.1=y.1:=hR he
    rcases x with ⟨r,a⟩
    rcases y with ⟨s,b⟩
    change r=s at hr
    subst s
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hIJ))
  have hRow(r:Rows):Pairwise (fun i j:Fin (k r)=>Disjoint (S ⟨r,i⟩) (S ⟨r,j⟩)):=by
    intro i j hne
    exact actual_same_system_terminal_disjoint (P (target r)).Z (E r).core (E r).core
      (show 1≤ i.val+1 by omega) (show 1≤j.val+1 by omega)
      (hHit ⟨r,i⟩) (hHit ⟨r,j⟩) (Or.inl (fun he=>hne (Fin.ext (Nat.add_right_cancel (show i.val+1=j.val+1 from he)))))
  have hDiffCol(x y:T)(hr:roof x=roof y)(hne:x.2.val≠y.2.val):Disjoint (S x) (S y):=by
    rw [disjoint_iff_inter_eq_empty,←Set.not_nonempty_iff_eq_empty]
    exact fun h=>hne (hGeom x y (Or.inl hr) h).1
  have hDiffRoof(x y:T)(hx:x.2.val=0)(hy:y.2.val=0)(hne:roof x≠roof y):Disjoint (S x) (S y):=by
    rw [disjoint_iff_inter_eq_empty,←Set.not_nonempty_iff_eq_empty]
    exact fun h=>hne (hGeom x y (Or.inr ⟨hx,hy⟩) h).2.1
  have hSameHeight(x y:T)(hne:x≠y)(hc:x.2.val=y.2.val)(hr:roof x=roof y)(hh:k x.1=k y.1):Disjoint (S x) (S y):=by
    rw [disjoint_iff_inter_eq_empty,←Set.not_nonempty_iff_eq_empty]
    exact fun h=>hne ((hGeom x y (Or.inl hr) h).2.2 hh)
  let Outer:=physicalCross V (closure W)
  let Collar(j:ι):Set (Curve Ipar ℂ):=physicalCross (O j) (closure (K j))
  have hOuter(x:T)(hx:x.2.val=0):∀g∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Outer,length δ ρ≤length g ρ:=by
    intro g hg ρ hρ
    have hKW(i:ι):closure (K i)⊆closure W:=((hKO i).trans subset_closure).trans ((hOW i).trans subset_closure)
    have H(f:Λ)(hf:f∈(E x.1).core):=
      actual_planar_first_terminal_endpoints D0.jordan (fun i=>(DK i).jordan) hNest hDis hKW
        (P (target x.1)).Z f ((P (target x.1)).start f) (by simpa [hx] using hHit x f hf)
    exact actual_terminal_overflows_physical_collar (P (target x.1)).Z (C (target x.1))
      (P (target x.1)).FE (P (target x.1)).gamma (P (target x.1)).dom (fun f=>((P (target x.1)).ends f).1)
      (E x.1).core (show 1≤x.2.val+1 by omega) (hHit x) D0.jordan.isOpen isClosed_closure hWV
      (fun f hf=>by simpa [hx] using (H f hf).1) (fun f hf=>by simpa [hx] using (H f hf).2) hg hρ
  have hCollar(x:T):∀g∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Collar (roof x),length δ ρ≤length g ρ:=by
    intro g hg ρ hρ
    have H(f:Λ)(hf:f∈(E x.1).core):=
      actual_planar_terminal_collar_endpoints D0.jordan (fun i=>(DK i).jordan) hNest hDis hKO hOV hOD
        (P (target x.1)).Z f (show 1≤x.2.val+1 by omega) (hHit x f hf) (roof x) (hLabel' x f hf)
    exact actual_terminal_overflows_physical_collar (P (target x.1)).Z (C (target x.1))
      (P (target x.1)).FE (P (target x.1)).gamma (P (target x.1)).dom (fun f=>((P (target x.1)).ends f).1)
      (E x.1).core (show 1≤x.2.val+1 by omega) (hHit x) (DO (roof x)).jordan.isOpen isClosed_closure (hKO (roof x))
      (fun f hf=>(H f hf).1) (fun f hf=>(H f hf).2) hg hρ
  have hOuterW:width volume Outer=(ENNReal.ofReal CW.h)⁻¹:=
    actual_physical_annular_width D0.jordan.isOpen D0.jordan.isCompact_closure hW.isCompact_closure hWV CW
  have hCollarW(j:ι):width volume (Collar j)=(ENNReal.ofReal (CO j).h)⁻¹:=
    actual_physical_annular_width (DO j).jordan.isOpen (DO j).jordan.isCompact_closure (DK j).jordan.isCompact_closure (hKO j) (CO j)
  have hOuterF:width volume Outer≠∞:=by rw [hOuterW];exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 CW.chart.af.h_pos)
  have hCollarF(j:ι):width volume (Collar j)≠∞:=by rw [hCollarW];exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 (CO j).chart.af.h_pos)
  have hRet':(5/6:ℝ)*Y≤∑r:Rows,(width volume (G r)).toReal:=by
    simpa only [G,hWidth] using hRet
  have HQ:=actual_selected_terminals_QA m hm k hk ⟨rmax,rfl⟩ G Γ S roof hCore hSm hS hOver hRow hDiffCol hDiffRoof hSameHeight
    Outer Collar hOuter hCollar hOuterF hCollarF hY.le hRet'
  rw [hOuterW,ENNReal.toReal_inv,ENNReal.toReal_ofReal CW.chart.af.h_pos.le] at HQ
  have hCR(j:ι):(width volume (Collar j)).toReal=(CO j).h⁻¹:=by
    rw [hCollarW j,ENNReal.toReal_inv,ENNReal.toReal_ofReal (CO j).chart.af.h_pos.le]
  simp_rw [hCR] at HQ
  exact HQ

end GeneralMultibrot.ActualPlanarPanelsQA
