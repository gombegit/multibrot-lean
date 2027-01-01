/- Recovery reconstruction: the exact finite physical escape arch
of the SAME selected thin source trim, and all analytic contour
lifts over its genuine target frontier parameters. -/
module
public import GeneralMultibrot.ActualALSewnEscapeArch
public import GeneralMultibrot.ActualALSewnOuterInverse
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualALSewnContourLifts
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
namespace GeneralMultibrot.ActualALProperTrimEscapeArch
set_option maxHeartbeats 3500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_exact_trim_escape_arch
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
    (hUc:IsCompact (closure (region A.D J R.G)))
    (hUi:interior (closure (region A.D J R.G))=region A.D J R.G):
    let U:=region A.D J R.G
    IsOpen U∧closure U⊆A.D∧
    ∃Z:Arch ℂ (Option (Disk D w M)),Z.W=A.D∧
      (∀I,Z.isle (some I)=closedDisk D w M I∧Z.intr (some I)=openDisk D w M I)∧
      Z.isle none=Uᶜ∧Z.intr none=(closure U)ᶜ∧
      (∀I,closedDisk D w M I⊆U)∧
      ∃n:ℕ,∃Γ:Fin n→ℝ→ℂ,(∀i x,DifferentiableAt ℝ (Γ i) x)∧
      ∀z∈A.D,(∃I,z∈Z.isle I∧z∉Z.intr I)→∃j,z∈Γ j '' Icc 0 1:=by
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
  have hDiff:∀i x,DifferentiableAt ℝ (C i) x:=by
    rintro (_|i) x
    · exact actual_target_contour_diff U₀ hr₀ hr₀h x
    · exact actual_target_contour_diff (U₁ i) (hr i) (hrh i) x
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
  choose n Γ hΓd hΓM hΓAll using fun i=>actual_sewn_contour_lifts D hd hCV (C i) (hDiff i) (hAvoid i)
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
  refine ⟨hUo,hUD,Z,rfl,fun _=>⟨rfl,rfl⟩,rfl,rfl,hDiskIn,
    Fintype.card E,Γ',fun i=>hΓd (F.symm i).1 (F.symm i).2,?_⟩
  intro z hzD hz
  obtain ⟨I,hzI,hNo⟩:=hz
  cases I with
  | none =>
    change z∉U at hzI
    change ¬z∉closure U at hNo
    have hZ:z∈region A.D (closure J) R.G:=hUC ▸ not_not.mp hNo
    have hF:R.G z∈frontier J:=hJ₀.isOpen.frontier_eq.symm ▸ ⟨hZ.2,fun h=>hzI ⟨hzD,h⟩⟩
    exact hAll none z hzD hF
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
    exact hAll (some i) z hzD hF

end GeneralMultibrot.ActualALProperTrimEscapeArch
