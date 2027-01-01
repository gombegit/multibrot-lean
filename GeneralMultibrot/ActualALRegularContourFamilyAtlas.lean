/-
Exact common transverse contact atlas for finitely many actual
contours. All inverse coordinate roots in the compact contour
parameter pieces are enumerated, and the combined physical heights
preserve their strict order across different contours.
-/
module
public import GeneralMultibrot.ActualALRegularContactBranchAtlas
public import Mathlib.Tactic.Choose
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot.ActualALRegularContactBranchAtlas
namespace GeneralMultibrot.ActualALRegularContourFamilyAtlas
set_option maxHeartbeats 1800000
set_option Elab.async false

/-- This is the finite common-label version of the exact regular-level
atlas. The real and vertical coordinates are obtained from the same
inverse lifted contour maps; the distinct-height hypothesis concerns
actual projected contacts, not merely separate parameter indices. -/
theorem actual_regular_contour_family_atlas {ι:Type}[Finite ι]
    (K:ι→Set ℝ)(hK:∀i,IsCompact (K i))(f df z:ι→ℝ→ℝ)
    (hf:∀i,ContinuousOn (f i) (K i))(hz:∀i,ContinuousOn (z i) (K i))(x₀:ℝ)
    (hFin:∀i,{t∈K i|f i t=x₀}.Finite)
    (hInterior:∀i, ∀t∈K i,f i t=x₀→t∈interior (K i))
    (hDer:∀i, ∀t∈K i,f i t=x₀→HasStrictDerivAt (f i) (df i t) t)
    (hNon:∀i, ∀t∈K i,f i t=x₀→df i t≠0)
    (hDistinct:∀(i j:ι)(t:↥{v∈K i|f i v=x₀})(s:↥{v∈K j|f j v=x₀}),
      (⟨i,t⟩:Σ i:ι,↥{v∈K i|f i v=x₀})≠⟨j,s⟩→z i t.val≠z j s.val):
    let R:=Σi:ι,↥{t∈K i|f i t=x₀}
    ∃V:Set ℝ,IsOpen V∧x₀∈V∧
      ∃H:R→ℝ→ℝ,
      (∀a:R,ContinuousOn (H a) V∧H a x₀=z a.1 a.2.val)∧
      (∀y∈V,∀v:ℝ,(∃i,∃t∈K i,f i t=y∧z i t=v)↔∃a:R,H a y=v)∧
      (∀y∈V,Injective (fun a:R=>H a y))∧
      ∀y∈V,∀a b:R,z a.1 a.2.val<z b.1 b.2.val→H a y<H b y:=by
  classical
  let R:=Σi:ι,↥{t∈K i|f i t=x₀}
  let :Fintype ι:=Fintype.ofFinite ι
  let (i:ι):Fintype ↥{t∈K i|f i t=x₀}:=(hFin i).fintype
  have hSingle(i:ι):∀t∈K i,∀s∈K i,f i t=x₀→f i s=x₀→t≠s→z i t≠z i s:=by
    intro t ht s hs htEq hsEq hne
    exact hDistinct i i ⟨t,ht,htEq⟩ ⟨s,hs,hsEq⟩ (fun he=>hne (by
      exact congrArg (fun a:R=>a.2.val) he))
  choose V hVo hVx b hb hClass hInj hOrd using fun i=>
    actual_regular_contact_branch_atlas (K i) (hK i) (f i) (df i) (z i) (hf i) (hz i)
      x₀ (hFin i) (hInterior i) (hDer i) (hNon i) (hSingle i)
  let V₀:Set ℝ:=⋂i:ι,V i
  have hV₀o:IsOpen V₀:=isOpen_iInter_of_finite hVo
  have hV₀:x₀∈V₀:=mem_iInter.2 hVx
  let H:R→ℝ→ℝ:=fun a y=>z a.1 (b a.1 a.2 y)
  have hHc(a:R):ContinuousOn (H a) V₀:=by
    have hbC:ContinuousOn (b a.1 a.2) V₀:=
      ((hb a.1 a.2).1).mono (fun y hy=>mem_iInter.1 hy a.1)
    have hbK:MapsTo (b a.1 a.2) V₀ (K a.1):=by
      intro y hy
      exact ((hClass a.1 y (mem_iInter.1 hy a.1) _).2 ⟨a.2,rfl⟩).1
    exact (hz a.1).comp hbC hbK
  have hH0(a:R):H a x₀=z a.1 a.2.val:=by
    change z a.1 (b a.1 a.2 x₀)=z a.1 a.2.val
    rw [(hb a.1 a.2).2]
  have hExact(y:ℝ)(hy:y∈V₀)(v:ℝ):
      (∃i,∃t∈K i,f i t=y∧z i t=v)↔∃a:R,H a y=v:=by
    constructor
    · rintro ⟨i,t,ht,he,hzv⟩
      obtain ⟨s,hs⟩:=(hClass i y (mem_iInter.1 hy i) t).1 ⟨ht,he⟩
      exact ⟨⟨i,s⟩,by change z i (b i s y)=v;rw [←hs];exact hzv⟩
    · rintro ⟨a,ha⟩
      have ht: b a.1 a.2 y∈K a.1∧f a.1 (b a.1 a.2 y)=y:=
        (hClass a.1 y (mem_iInter.1 hy a.1) _).2 ⟨a.2,rfl⟩
      exact ⟨a.1,b a.1 a.2 y,ht.1,ht.2,ha⟩
  let Q(a:R×R):Set ℝ:=if z a.1.1 a.1.2.val<z a.2.1 a.2.2.val
    then V₀∩{y|H a.1 y<H a.2 y} else V₀
  have hQo(a:R×R):IsOpen (Q a):=by
    by_cases h:z a.1.1 a.1.2.val<z a.2.1 a.2.2.val
    · simp only [Q, ite_eq_left h]
      exact ((hHc a.1).prodMk (hHc a.2)).isOpen_inter_preimage hV₀o
        (show IsOpen {s:ℝ×ℝ|s.1<s.2} from isOpen_lt continuous_fst continuous_snd)
    · simp only [Q, ite_eq_right h];exact hV₀o
  have hQ(a:R×R):x₀∈Q a:=by
    by_cases h:z a.1.1 a.1.2.val<z a.2.1 a.2.2.val
    · simp only [Q, ite_eq_left h];refine ⟨hV₀,?_⟩
      change H a.1 x₀<H a.2 x₀
      rw [hH0 a.1,hH0 a.2];exact h
    · simp only [Q, ite_eq_right h];exact hV₀
  let U:Set ℝ:=V₀∩⋂a:R×R,Q a
  have hOrd'(y:ℝ)(hy:y∈U)(a b:R)(h:z a.1 a.2.val<z b.1 b.2.val):H a y<H b y:=by
    have hc:y∈Q (a,b):=mem_iInter.1 hy.2 (a,b)
    simp only [Q, ite_eq_left h] at hc
    exact hc.2
  refine ⟨U,hV₀o.inter (isOpen_iInter_of_finite hQo),⟨hV₀,mem_iInter.2 hQ⟩,H,
    (fun a=>⟨(hHc a).mono inter_subset_left,hH0 a⟩),
    (fun y hy=>hExact y hy.1),?_,hOrd'⟩
  intro y hy a b he
  by_contra hn
  have hne:z a.1 a.2.val≠z b.1 b.2.val:=hDistinct a.1 b.1 a.2 b.2 hn
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (ne_of_lt (hOrd' y hy a b hlt)) he
  · exact (ne_of_lt (hOrd' y hy b a hgt)) he.symm

end GeneralMultibrot.ActualALRegularContourFamilyAtlas
