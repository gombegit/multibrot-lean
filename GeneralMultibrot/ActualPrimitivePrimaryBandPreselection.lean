/- Actual finite physical canonical middle compact sets and uniform
terminal bands are chosen BEFORE the positive fine refinement.
Only primary original phase cores must avoid those middle sets.
Younger fine inverse cores remain valid interior walk contacts.
Refine every fine positive disk in its own isolated broad top
contour, and primary positive disks additionally outside the
preselected compact middle. Source-only under disk guard. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalUniformTails
public import GeneralMultibrot.PrimitiveActualCompleteDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.ActualPrimitiveCanonicalUniformTails
namespace GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
set_option maxHeartbeats 5500000

section rechoice
variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{m:ℕ}{a:Fin m→Arc P h}
variable (H:Sys Y N P h)(D:MeasuredCanonicalFamily H a)
theorem actual_joint_family_replacement (hne:∀i j,i≠j→¬(a i).Rel H.pos (a j)):
    ∃D':MeasuredCanonicalFamily H a,(∀i,D'.X i=D.X i)∧
      (∀i,JointEnds (h (a i).e) (D'.R i).lo (D'.R i).hi (D'.R i).W (D'.R i).Φ):=by
  obtain ⟨D',hD'⟩:=exists_measured_canonical_family_joint H a hne
  exact ⟨D',fun i=>by rw[D'.width_eq,D.width_eq,←(D'.R i).wid,←(D.R i).wid],hD'⟩
end rechoice

variable {p m q:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable (hJoint:∀i,JointEnds (h (a i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)
variable (G Wold:Fin q→Set ℂ)(prim:Fin p↪Fin q)
variable (hPhase:∀i,G (prim i)=K i)(hOld:∀j,G j⊆Wold j)
variable (hOpen:∀j,IsOpen (Wold j))(hDis:Pairwise (Disjoint on fun j=>closure (Wold j)))
abbrev Horiz(D:MeasuredCanonicalFamily H a):Type:=
  {j:Fin m//0<D.X j∧(a j).e≠none∧(a j).f≠none}
variable (u:Horiz H D)
def src:Fin p:=Classical.choose (Option.ne_none_iff_exists'.1 u.property.2.1)
def dst:Fin p:=Classical.choose (Option.ne_none_iff_exists'.1 u.property.2.2)
-- The getD default is irrelevant for the two actual inner labels.
theorem src_eq:(a u.val).e=some (src H D u):=by
  unfold src
  exact Classical.choose_spec (Option.ne_none_iff_exists'.1 u.property.2.1)
theorem dst_eq:(a u.val).f=some (dst H D u):=by
  unfold dst
  exact Classical.choose_spec (Option.ne_none_iff_exists'.1 u.property.2.2)
structure Bands where
  δ:ℝ
  δpos:0<δ
  δsmall:δ<1/2
  low:∀x∈Icc (0:ℝ) (D.X u.val),∀y∈Ioc (0:ℝ) δ,D.q u.val ((x:ℂ)+y*I)∈Wold (prim (src H D u))
  high:∀x∈Icc (0:ℝ) (D.X u.val),∀y∈Ico (1-δ) (1:ℝ),D.q u.val ((x:ℂ)+y*I)∈Wold (prim (dst H D u))
include hJoint hPhase hOld hOpen in
theorem actual_bands:Nonempty (Bands H D Wold prim u):=by
  have hL:Wold (prim (src H D u))∈physicalF U K (a u.val).e:=by
    rw[src_eq H D u]
    exact (hOpen _).mem_nhdsSet.2 (hPhase _ ▸ hOld _)
  have hR:Wold (prim (dst H D u))∈physicalF U K (a u.val).f:=by
    rw[dst_eq H D u]
    exact (hOpen _).mem_nhdsSet.2 (hPhase _ ▸ hOld _)
  obtain ⟨l,hl,hl1,hLow⟩:=actual_uniform_start H D hJoint u.val u.property.1 _ hL
  obtain ⟨r,hr,hr1,hHigh⟩:=actual_uniform_finish H D hJoint u.val u.property.1 _ hR
  let δ:=min l r/2
  have hδ:0<δ:=half_pos (lt_min hl hr)
  have hδL:δ<l:= (half_lt_self (lt_min hl hr)).trans_le (min_le_left _ _)
  have hδR:δ<r:= (half_lt_self (lt_min hl hr)).trans_le (min_le_right _ _)
  exact ⟨⟨δ,hδ,hδL.trans hl1,fun x hx y hy=>hLow x hx y ⟨hy.1,hy.2.trans_lt hδL⟩,
    fun x hx y hy=>hHigh x hx y ⟨(sub_lt_sub_left hδR _).trans_le hy.1,hy.2⟩⟩⟩
variable (B:Bands H D Wold prim u)
def middleBox:Set ℂ:=Icc (0:ℝ) (D.X u.val) ×ℂ Icc B.δ (1-B.δ)
def middleSet:Set ℂ:=D.q u.val ''middleBox H D Wold prim u B
theorem actual_middleBox_shift(z:ℂ)(hz:z∈middleBox H D Wold prim u B):
    z+1∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.R u.val).W:=by
  have hh:=actual_trimmed_real_inside H D u.val u.property.1 z.re hz.1
  have hre : (z+1).re = z.re+1 :=
    (Complex.add_re z 1).trans (congrArg (fun t : ℝ => z.re+t) Complex.one_re)
  have him : (z+1).im = z.im :=
    (Complex.add_im z 1).trans ((congrArg (fun t : ℝ => z.im+t) Complex.one_im).trans (add_zero z.im))
  have hi : z.im ∈ Ioo (0:ℝ) 1 :=
    ⟨B.δpos.trans_le hz.2.1, hz.2.2.trans_lt (sub_lt_self _ B.δpos)⟩
  change (z+1).re ∈ Ioo (0:ℝ) (D.R u.val).W ∧ (z+1).im ∈ Ioo (0:ℝ) 1
  exact ⟨hre.symm ▸ hh, him.symm ▸ hi⟩
theorem actual_middle_compact:IsCompact (middleSet H D Wold prim u B):=by
  have hC:IsCompact (middleBox H D Wold prim u B):=isCompact_Icc.reProdIm isCompact_Icc
  have hD:ContinuousOn (D.q u.val) (middleBox H D Wold prim u B):=by
    have hEq:D.q u.val=fun z=>P (a u.val).e ((D.R u.val).Φ (z+1)):=funext (D.chart_eq u.val)
    rw[hEq]
    exact ((H.af (a u.val).e).diff.continuousOn.comp
      ((D.R u.val).q.d.continuousOn.comp (by fun_prop) (actual_middleBox_shift H D Wold prim u B))
      (fun z hz=>(D.R u.val).q.m (actual_middleBox_shift H D Wold prim u B z hz)))
  exact hC.image_of_continuousOn hD
theorem actual_middle_inside:middleSet H D Wold prim u B⊆physicalDomain U K:=by
  rintro z ⟨w,hw,rfl⟩
  rw[D.chart_eq]
  exact (H.af (a u.val).e).maps ((D.R u.val).q.m (actual_middleBox_shift H D Wold prim u B w hw))

variable (bands:∀u:Horiz H D,Bands H D Wold prim u)
def allMiddle:Set ℂ:=⋃u,middleSet H D Wold prim u (bands u)
theorem actual_all_middle_compact:IsCompact (allMiddle H D Wold prim bands):=
  isCompact_iUnion (fun u=>actual_middle_compact H D Wold prim u (bands u))
theorem actual_all_middle_inside:allMiddle H D Wold prim bands⊆physicalDomain U K:=
  iUnion_subset (fun u=>actual_middle_inside H D Wold prim u (bands u))
/-- Each original fine core keeps its own broad contour; additionally
only primary cores avoid the compact middle. These neighborhoods are
actual open inputs to the genuine finite original-core cutoff. -/
def refineNeighborhood(j:Fin q):Set ℂ:=Wold j∩(if j∈range prim then (allMiddle H D Wold prim bands)ᶜ else univ)
include hPhase hOld hOpen in
theorem actual_refine_target(j:Fin q):
    IsOpen (refineNeighborhood H D Wold prim bands j)∧G j⊆refineNeighborhood H D Wold prim bands j:=by
  unfold refineNeighborhood
  by_cases h:j∈range prim
  · rw[if_pos h]
    refine ⟨(hOpen _).inter (actual_all_middle_compact H D Wold prim bands).isClosed.isOpen_compl,subset_inter (hOld _) ?_⟩
    obtain ⟨i,rfl⟩:=h
    rw[hPhase]
    intro z hz hn
    exact (actual_all_middle_inside H D Wold prim bands hn).2 (mem_iUnion.2 ⟨i,hz⟩)
  · rw[if_neg h,inter_univ];exact ⟨hOpen _,hOld _⟩
variable (Wnew:Fin q→Set ℂ)
variable (hNew:∀j,closure (Wnew j)⊆refineNeighborhood H D Wold prim bands j)
include hDis hNew in
theorem actual_primary_hit_bands (u:Horiz H D)(x:ℝ)(hx:x∈Ioo (0:ℝ) (D.X u.val))
    (y:ℝ)(hy:y∈Ioo (0:ℝ) 1)(i:Fin p)
    (hi:D.q u.val ((x:ℂ)+y*I)∈closure (Wnew (prim i))):
    (y≤(bands u).δ∧i=src H D u)∨(1-(bands u).δ≤y∧i=dst H D u):=by
  have hOwn:D.q u.val ((x:ℂ)+y*I)∈Wold (prim i):=(hNew _ hi).1
  by_cases hL:y≤(bands u).δ
  · have hLeft: D.q u.val ((x:ℂ)+y*I)∈Wold (prim (src H D u)):=(bands u).low x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1,hL⟩
    refine Or.inl ⟨hL,?_⟩
    by_contra hn
    exact disjoint_left.1 (hDis (fun he=>hn (prim.injective he))) (subset_closure hOwn) (subset_closure hLeft)
  by_cases hR:1-(bands u).δ≤y
  · have hRight: D.q u.val ((x:ℂ)+y*I)∈Wold (prim (dst H D u)):=(bands u).high x ⟨hx.1.le,hx.2.le⟩ y ⟨hR,hy.2⟩
    refine Or.inr ⟨hR,?_⟩
    by_contra hn
    exact disjoint_left.1 (hDis (fun he=>hn (prim.injective he))) (subset_closure hOwn) (subset_closure hRight)
  exfalso
  have hn:D.q u.val ((x:ℂ)+y*I)∉allMiddle H D Wold prim bands:=by
    have hh:=(hNew _ hi).2
    rwa[if_pos (mem_range_self i)] at hh
  apply hn
  refine mem_iUnion.2 ⟨u,mem_image_of_mem _ ?_⟩
  exact ⟨by simpa using (show x∈Icc 0 (D.X u.val) from ⟨hx.1.le,hx.2.le⟩),
    by simpa using (show y∈Icc (bands u).δ (1-(bands u).δ) from ⟨(not_le.1 hL).le,(not_le.1 hR).le⟩)⟩
end GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
