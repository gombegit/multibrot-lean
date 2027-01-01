/- Recovery reconstruction: the exact finite physical escape arch
of the SAME selected thin source trim, and all analytic contour
lifts over its genuine target frontier parameters. -/
module
public import GeneralMultibrot.ActualALProperTrimEscapeArch
public import GeneralMultibrot.ActualALSewnAnnularContourStrict
public import GeneralMultibrot.ActualALSewnOuterInverse
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualALSewnContourLifts
public import GeneralMultibrot.ActualALSewnContourDedup
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnEscapeArch
open GeneralMultibrot.ActualALSewnContourLifts GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALSewnAnnularContourStrict
open GeneralMultibrot.ActualALSewnContourDedup
namespace GeneralMultibrot.ActualALProperTrimEscapeArchC1Dedup
set_option maxHeartbeats 3500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_exact_trim_escape_arch_contDiff_dedup
    (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (hDis:Pairwise (Disjoint on fun i=>closure (M.V i)))
    (hCV:Disjoint Y' (criticalValueSet d c t))
    {X:Set ℂ}{N:ZMod p→Filter ℂ}{P:ZMod p→ℂ→ℂ}{h r:ZMod p→ℝ}
    (U₁:∀i,AF X (N i) (P i) (h i))(hr:∀i,0<r i)(hrh:∀i,r i<h i)
    (hFront:∀i,frontier (M.V i)=(fun x:ℝ=>P i ((x:ℂ)+(r i:ℂ)*I)) '' Icc 0 1)
    (hFReg:∀i,Disjoint (frontier (M.V i)) (punctures R))
    {J:Set ℂ}(hJ₀:TauCeti.IsJordanDomain J)(hJD:closure J⊆B.D)
    (hIn:∀i,closure (M.V i)⊆J)
    (P₀:ℂ→ℂ)(h₀ r₀:ℝ)(U₀:AF X (outerF B.D) P₀ h₀)(hr₀:0<r₀)(hr₀h:r₀<h₀)
    (hFront₀:frontier J=(fun x:ℝ=>P₀ ((x:ℂ)+(r₀:ℂ)*I)) '' Icc 0 1)
    (hFReg₀:Disjoint (frontier J) (punctures R))
    (hInj₀:InjOn (fun x:ℝ=>P₀ ((x:ℂ)+(r₀:ℂ)*I)) (Ioo 0 1))
    (hInj:∀i,InjOn (fun x:ℝ=>P i ((x:ℂ)+(r i:ℂ)*I)) (Ioo 0 1))
    (hUc:IsCompact (closure (region A.D J R.G)))
    (hUi:interior (closure (region A.D J R.G))=region A.D J R.G):
    let U:=region A.D J R.G
    IsOpen U∧closure U⊆A.D∧
    ∃Z:Arch ℂ (Option (Disk D w M)),Z.W=A.D∧
      (∀I,Z.isle (some I)=closedDisk D w M I∧Z.intr (some I)=openDisk D w M I)∧
      Z.isle none=Uᶜ∧Z.intr none=(closure U)ᶜ∧
      (∀I,closedDisk D w M I⊆U)∧
      ∃n:ℕ,∃Γ:Fin n→ℝ→ℂ,(∀i x,ContDiffAt ℝ 1 (Γ i) x)∧
      (∀z∈A.D,(∃I,z∈Z.isle I∧z∉Z.intr I)→∃j,z∈Γ j '' Icc 0 1)∧
      (∀j x,Γ j x∈A.D∧∃I,Γ j x∈Z.isle I∧Γ j x∉Z.intr I)∧
      ∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→Γ i u=Γ j v→i=j∧u=v:=by
  let U:=region A.D J R.G
  have hUo:IsOpen U:=actual_region_open A.Dopen hJ₀.isOpen R.diff.continuousOn
  have hUC:closure U=region A.D (closure J) R.G:=
    actual_region_closure_eq D hJ₀.isBounded.isCompact_closure hJD
  have hUD:closure U⊆A.D:=hUC.symm ▸ inter_subset_left
  have hDiskIn(I:Disk D w M):closedDisk D w M I⊆U:=by
    intro z hz
    have hIm:z∈region A.D (closure (M.V (ov D w M I))) R.G:=
      (actual_whole_closed_inverse D w M hd hJ hJV hReg _).symm ▸ mem_iUnion.2 ⟨⟨I,rfl⟩,hz⟩
    exact ⟨hIm.1,hIn _ hIm.2⟩
  letI:Finite (Disk D w M):=actual_disk_finite D w M
  let Z:Arch ℂ (Option (Disk D w M)):=actual_escape_arch_of_physical_holes A.D U
    (openDisk D w M) hUo hUi (actual_openDisk_open D w M) hDiskIn
    (fun _ _ hn=>actual_disjoint_closed_disks D w M hd hJ hJV hReg hDis hn)
  let C:Option (ZMod p)→ℝ→ℂ:=fun i=>i.elim
    (fun x=>P₀ ((x:ℂ)+(r₀:ℂ)*I)) (fun j x=>P j ((x:ℂ)+(r j:ℂ)*I))
  let V:Option (ZMod p)→Set ℂ:=fun i=>i.elim J M.V
  have hFr:∀i,frontier (V i)=C i '' Icc 0 1:=by
    rintro (_|i)
    · exact hFront₀
    · exact hFront i
  have hPoint:∀i x,C i x∈frontier (V i):=by
    rintro (_|i) x
    · exact actual_all_target_contour_values U₀ hr₀ hr₀h hFront₀ x
    · exact actual_all_target_contour_values (U₁ i) (hr i) (hrh i) (hFront i) x
  have hAvoid:∀i x,C i x∈target R:=by
    rintro (_|i) x
    · exact ⟨hJD (frontier_subset_closure (hPoint none x)),fun h=>disjoint_left.1 hFReg₀ (hPoint none x) h⟩
    · exact ⟨hJV i (frontier_subset_closure (hPoint (some i) x)),fun h=>disjoint_left.1 (hFReg i) (hPoint (some i) x) h⟩
  have hLift(i:Option (ZMod p)):
      ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
        (∀j u,ContDiffAt ℝ 1 (Q j) u)∧
        (∀j u,Q j u∈A.D∧R.G (Q j u)=C i u)∧
        ∀u z,z∈A.D→R.G z=C i u→∃j,Q j u=z:=by
    cases i with
    | none =>
      exact actual_sewn_annular_contour_lifts_contDiff D hd hCV U₀ hr₀ hr₀h (hAvoid none)
    | some i =>
      exact actual_sewn_annular_contour_lifts_contDiff D hd hCV (U₁ i) (hr i) (hrh i) (hAvoid (some i))
  choose n Γ hΓd hΓM hΓAll using hLift
  let E:=Σi:Option (ZMod p),Fin (n i)
  let F:=Fintype.equivFin E
  let Γ':Fin (Fintype.card E)→ℝ→ℂ:=fun i=>Γ (F.symm i).1 (F.symm i).2
  have hAll(i:Option (ZMod p))(z:ℂ)(hz:z∈A.D)(hG:R.G z∈frontier (V i)):
      ∃j,z∈Γ' j '' Icc 0 1:=by
    rw[hFr i] at hG
    obtain ⟨x,hx,hxG⟩:=hG
    obtain ⟨j,hj⟩:=hΓAll i x z hz hxG.symm
    refine ⟨F ⟨i,j⟩,x,hx,?_⟩
    unfold Γ'
    erw [F.symm_apply_apply]
    exact hj
  have hRev(i:Option (ZMod p))(j:Fin (n i))(x:ℝ):
      Γ i j x∈A.D∧∃I,Γ i j x∈Z.isle I∧Γ i j x∉Z.intr I:=by
    have hM:=hΓM i j x
    have hG:R.G (Γ i j x)∈frontier (V i):=hM.2.symm ▸ hPoint i x
    refine ⟨hM.1,?_⟩
    cases i with
    | none =>
      change R.G (Γ none j x)∈frontier J at hG
      rw [hJ₀.isOpen.frontier_eq] at hG
      have hCl:Γ none j x∈closure U:=hUC.symm ▸ ⟨hM.1,hG.1⟩
      refine ⟨none,?_,?_⟩
      · change Γ none j x∉U
        intro hu
        exact hG.2 hu.2
      · change ¬Γ none j x∉closure U
        exact not_not.mpr hCl
    | some i =>
      change R.G (Γ (some i) j x)∈frontier (M.V i) at hG
      rw [(hJ i).isOpen.frontier_eq] at hG
      have hCl:Γ (some i) j x∈region A.D (closure (M.V i)) R.G:=⟨hM.1,hG.1⟩
      rw [actual_whole_closed_inverse D w M hd hJ hJV hReg i] at hCl
      obtain ⟨I,hI⟩:=mem_iUnion.1 hCl
      refine ⟨some I.val,hI,?_⟩
      intro hInOpen
      have hInTarget:R.G (Γ (some i) j x)∈M.V (ov D w M I.val):=
        (connectedComponentIn_subset _ _ hInOpen).2
      rw [I.property] at hInTarget
      exact hG.2 hInTarget
  have hTargetSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→C i u=C j v→i=j∧u=v:=by
    intro i j u v hu hv he
    have hEq:i=j:=by
      by_contra hne
      cases i with
      | none =>
        cases j with
        | none => exact hne rfl
        | some j =>
          have hF:C none u∈frontier J:=hPoint none u
          have hV:C none u∈J:=hIn j (frontier_subset_closure (he.symm ▸ hPoint (some j) v))
          exact ((hJ₀.isOpen.frontier_eq ▸ hF).2) hV
      | some i =>
        cases j with
        | none =>
          have hF:C none v∈frontier J:=hPoint none v
          have hV:C none v∈J:=hIn i (frontier_subset_closure (he ▸ hPoint (some i) u))
          exact ((hJ₀.isOpen.frontier_eq ▸ hF).2) hV
        | some j =>
          have hij:i≠j:=fun h=>hne (congrArg some h)
          have hi:C (some i) u∈closure (M.V i):=frontier_subset_closure (hPoint (some i) u)
          have hj:C (some i) u∈closure (M.V j):=he.symm ▸ frontier_subset_closure (hPoint (some j) v)
          exact (disjoint_left.1 (hDis hij)) hi hj
    subst j
    refine ⟨rfl,?_⟩
    cases i with
    | none => exact hInj₀ hu hv he
    | some i => exact hInj i hu hv he
  obtain ⟨m,Q,hQ1,hRange,hSep⟩:=actual_sewn_contour_dedup D C
    (fun i:Fin (Fintype.card E)=>(F.symm i).1) Γ' hAvoid
    (fun i=>continuous_iff_continuousAt.2 fun u=>(hΓd (F.symm i).1 (F.symm i).2 u).continuousAt)
    (fun i=>hΓd (F.symm i).1 (F.symm i).2)
    (fun i=>hΓM (F.symm i).1 (F.symm i).2) hTargetSep
  have hAll'(i:Option (ZMod p))(z:ℂ)(hz:z∈A.D)(hG:R.G z∈frontier (V i)):
      ∃j,z∈Q j '' Icc 0 1:=by
    obtain ⟨j,hj⟩:=hAll i z hz hG
    have ha:Γ' j∈range Q:=hRange.symm ▸ mem_range_self j
    obtain ⟨k,hk⟩:=ha
    exact ⟨k,hk.symm ▸ hj⟩
  refine ⟨hUo,hUD,Z,rfl,fun _=>⟨rfl,rfl⟩,rfl,rfl,hDiskIn,
    m,Q,hQ1,?_,?_,hSep⟩
  · intro z hzD hz
    obtain ⟨I,hzI,hNo⟩:=hz
    cases I with
    | none =>
      change z∉U at hzI
      change ¬z∉closure U at hNo
      have hZ:z∈region A.D (closure J) R.G:=hUC ▸ not_not.mp hNo
      have hF:R.G z∈frontier J:=hJ₀.isOpen.frontier_eq.symm ▸ ⟨hZ.2,fun h=>hzI ⟨hzD,h⟩⟩
      exact hAll' none z hzD hF
    | some I =>
      let i:=ov D w M I
      let a:ℂ:=sheetAt D w M i (diskRep D w M I)
      have ha:a∈region A.D (M.V i) R.G:=actual_mark_in_region D w M i (diskRep D w M I)
      have hzFr:z∈frontier (connectedComponentIn (region A.D (M.V i) R.G) a):=by
        change z ∈ frontier (openDisk D w M I)
        rw[(actual_openDisk_open D w M I).frontier_eq]
        exact ⟨hzI,hNo⟩
      have hF:=(actual_region_component_frontier A.Dopen (hJ i).isOpen R.diff.continuousOn
        R.maps R.proper (hJ i).isBounded.isCompact_closure (hJV i) ha hzFr).2
      exact hAll' (some i) z hzD hF
  · intro j x
    have ha:Q j∈range Γ':=hRange ▸ mem_range_self j
    obtain ⟨k,hk⟩:=ha
    rw [←hk]
    exact hRev (F.symm k).1 (F.symm k).2 x

end GeneralMultibrot.ActualALProperTrimEscapeArchC1Dedup
