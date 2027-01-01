/-
Local classification of the actual literal gap between two adjacent
regular contact branches. The exact physical boundary equivalence,
not just a one-sided covering of contours, is used. Endpoint labels
remain fixed; the entire joint gap is either free or in one same
island, and the free alternative supplies the actual proper homotopy.
-/
module
public import GeneralMultibrot.ActualALRegularContactSideConstancy
public import GeneralMultibrot.ActualALContinuousContactGapBlock
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped unitInterval
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALRegularContactSideConstancy
open GeneralMultibrot.ActualALContinuousContactGapBlock
namespace GeneralMultibrot.ActualALRegularAdjacentContactBlock
set_option maxHeartbeats 2400000
set_option Elab.async false
local notation "J₀" => {t : ℝ // t ∈ Ioo (0 : ℝ) 1}

/-- A compact transverse block inside the common neighborhood of the
exact regular-contact atlas. The forbidden set is the complement of
the ambient physical source together with all actual closed islands
(including the outer one). It is exactly the raw free-gap domain of
this arch, not an enlargement. -/
theorem actual_regular_adjacent_contact_block {ι R:Type}
    (A:Arch ℂ ι)(q:ℂ→ℂ){u₀ u₁ v₀ v₁:ℝ}
    (hq:ContinuousOn q (Icc u₀ u₁ ×ℂ Icc v₀ v₁))
    (hAmbient:MapsTo q (Icc u₀ u₁ ×ℂ Icc v₀ v₁) A.W)
    (V:Set ℝ)(H:R→ℝ→ℝ)(hH:∀c,ContinuousOn (H c) V)
    (x₀:ℝ)(a b:R)(hab₀:H a x₀<H b x₀)
    (hOrd:∀x∈V,∀c d,H c x₀<H d x₀→H c x<H d x)
    (hAdj:∀c,c≠a→c≠b→H c x₀<H a x₀∨H b x₀<H c x₀)
    (hExact:∀x∈V,∀t:ℝ,
      ((x:ℂ)+(t:ℂ)*Complex.I∈Icc u₀ u₁ ×ℂ Icc v₀ v₁∧
        ∃i,q ((x:ℂ)+(t:ℂ)*Complex.I)∈A.isle i\A.intr i)↔∃c:R,H c x=t)
    {xL xR:ℝ}(hL:xL≤x₀)(hR:x₀≤xR)(hBlock:Icc xL xR⊆V):
    let F:Set ℂ:=A.Wᶜ∪⋃i,A.isle i
    (∃i j,∀x∈Icc xL xR,q ((x:ℂ)+(H a x:ℂ)*Complex.I)∈A.isle i∧
      q ((x:ℂ)+(H b x:ℂ)*Complex.I)∈A.isle j)∧
    (((∀x∈Icc xL xR,∀t∈Ioo (H a x) (H b x),q ((x:ℂ)+(t:ℂ)*Complex.I)∉F)∧
      ∀x y:ℝ,x∈Icc xL xR→y∈Icc xL xR→x≤y→
        ∃G:unitInterval×J₀→↥(Fᶜ),IsProperMap G∧
          (∀s:J₀,(G (0,s):ℂ)=q ((x:ℂ)+((H a x+(s:ℝ)*(H b x-H a x)):ℂ)*Complex.I))∧
          ∀s:J₀,(G (1,s):ℂ)=q ((y:ℂ)+((H a y+(s:ℝ)*(H b y-H a y)):ℂ)*Complex.I))∨
      ∃i,∀x∈Icc xL xR,∀t∈Ioo (H a x) (H b x),q ((x:ℂ)+(t:ℂ)*Complex.I)∈A.intr i):=by
  classical
  let W:Set ℂ:=Icc u₀ u₁ ×ℂ Icc v₀ v₁
  let F:Set ℂ:=A.Wᶜ∪⋃i,A.isle i
  let C:Set ℝ:=Icc xL xR
  have hx₀:x₀∈C:=⟨hL,hR⟩
  have hAB(x:ℝ)(hx:x∈C):H a x<H b x:=hOrd x (hBlock hx) a b hab₀
  have hEnd(x:ℝ)(hx:x∈C)(c:R):
      (x:ℂ)+(H c x:ℂ)*Complex.I∈W∧∃i,q ((x:ℂ)+(H c x:ℂ)*Complex.I)∈A.isle i\A.intr i:=
    (hExact x (hBlock hx) (H c x)).2 ⟨c,rfl⟩
  have hGood(x:ℝ)(hx:x∈C)(t:ℝ)(ht:t∈Icc (H a x) (H b x)):
      (x:ℂ)+(t:ℂ)*Complex.I∈W:=by
    have ha:x∈Icc u₀ u₁∧H a x∈Icc v₀ v₁:=by simpa [W, Complex.mem_reProdIm] using (hEnd x hx a).1
    have hb:x∈Icc u₀ u₁∧H b x∈Icc v₀ v₁:=by simpa [W, Complex.mem_reProdIm] using (hEnd x hx b).1
    have hY:t∈Icc v₀ v₁:=⟨ha.2.1.trans ht.1,ht.2.trans hb.2.2⟩
    simpa [W, Complex.mem_reProdIm] using (show x∈Icc u₀ u₁∧t∈Icc v₀ v₁ from ⟨ha.1,hY⟩)
  have hNoBoundary(x:ℝ)(hx:x∈C)(t:ℝ)(ht:t∈Ioo (H a x) (H b x)):
      ∀i,q ((x:ℂ)+(t:ℂ)*Complex.I)∉A.isle i\A.intr i:=by
    intro i hi
    obtain ⟨c,hc⟩:=(hExact x (hBlock hx) t).1 ⟨hGood x hx t ⟨ht.1.le,ht.2.le⟩,i,hi⟩
    have hca:c≠a:=fun h=>ht.1.ne (by rw [h] at hc; exact hc)
    have hcb:c≠b:=fun h=>ht.2.ne (by rw [h] at hc; exact hc.symm)
    rcases hAdj c hca hcb with h|h
    · exact (not_lt_of_ge ht.1.le) (hc ▸ hOrd x (hBlock hx) c a h)
    · exact (not_lt_of_ge ht.2.le) (hc ▸ hOrd x (hBlock hx) b c h)
  let : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let : PreconnectedSpace J₀:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hC(c:R):Continuous (fun x:C=>H c x.val):=
    continuousOn_iff_continuous_domRestrict.1 ((hH c).mono hBlock)
  let ep(c:R)(x:C):ℂ:=q ((x.val:ℂ)+(H c x.val:ℂ)*Complex.I)
  have hEp(c:R):Continuous (ep c):=by
    have hP:Continuous (fun x:C=>(x.val:ℂ)+(H c x.val:ℂ)*Complex.I):=
      (Complex.continuous_ofReal.comp continuous_subtypeVal).add
        ((Complex.continuous_ofReal.comp (hC c)).mul_const Complex.I)
    exact hq.comp_continuous hP (fun x=>(hEnd x.val x.property c).1)
  have hLabel(c:R):∃i,∀x:C,ep c x∈A.isle i:=by
    obtain ⟨i,hi,hi'⟩:=(hEnd x₀ hx₀ c).2
    have hRange:IsPreconnected (range (ep c)):=isPreconnected_range (hEp c)
    have hAll:∀z∈range (ep c),∃j,z∈A.isle j:=by
      rintro z ⟨x,rfl⟩
      obtain ⟨j,hj,_⟩:=(hEnd x.val x.property c).2
      exact ⟨j,hj⟩
    have hMeet:(range (ep c)∩A.isle i).Nonempty:=⟨ep c ⟨x₀,hx₀⟩,mem_range_self _,hi⟩
    exact ⟨i,fun x=>actual_contact_closed_island_constant hRange hAll hMeet (mem_range_self x)⟩
  obtain ⟨i,hi⟩:=hLabel a
  obtain ⟨j,hj⟩:=hLabel b
  refine ⟨⟨i,j,fun x hx=>⟨hi ⟨x,hx⟩,hj ⟨x,hx⟩⟩⟩,?_⟩
  let τ:C×J₀→ℝ:=fun p=>H a p.1.val+(p.2:ℝ)*(H b p.1.val-H a p.1.val)
  have hτ(p:C×J₀):τ p∈Ioo (H a p.1.val) (H b p.1.val):=by
    have hd:=sub_pos.2 (hAB p.1.val p.1.property)
    change H a p.1.val<H a p.1.val+(p.2:ℝ)*(H b p.1.val-H a p.1.val)∧
      H a p.1.val+(p.2:ℝ)*(H b p.1.val-H a p.1.val)<H b p.1.val
    exact ⟨by nlinarith [mul_pos p.2.property.1 hd],
      by nlinarith [mul_pos (sub_pos.2 p.2.property.2) hd]⟩
  have hτc:Continuous τ:=( (hC a).comp continuous_fst).add
    ((continuous_subtypeVal.comp continuous_snd).mul
      (((hC b).comp continuous_fst).sub ((hC a).comp continuous_fst)))
  let pos:C×J₀→ℂ:=fun p=>q ((p.1.val:ℂ)+(τ p:ℂ)*Complex.I)
  have hPosc:Continuous pos:=hq.comp_continuous
    ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp hτc).mul_const Complex.I))
    (fun p=>hGood p.1.val p.1.property (τ p) ⟨(hτ p).1.le,(hτ p).2.le⟩)
  have hPC:IsPreconnected (range pos):=isPreconnected_range hPosc
  have hNo:∀z∈range pos,∀i,z∉A.isle i\A.intr i:=by
    rintro z ⟨p,rfl⟩
    exact hNoBoundary p.1.val p.1.property (τ p) (hτ p)
  have hActual(x:ℝ)(hx:x∈C)(t:ℝ)(ht:t∈Ioo (H a x) (H b x)):
      q ((x:ℂ)+(t:ℂ)*Complex.I)∈range pos:=by
    have hd:0<H b x-H a x:=sub_pos.2 (hAB x hx)
    let u:J₀:=⟨(t-H a x)/(H b x-H a x),
      div_pos (sub_pos.2 ht.1) hd,(div_lt_iff₀ hd).2 (by linarith [ht.2])⟩
    have hτeq:τ (⟨x,hx⟩,u)=t:=by
      change H a x+(t-H a x)/(H b x-H a x)*(H b x-H a x)=t
      field_simp [hd.ne']
      ring
    exact ⟨(⟨x,hx⟩,u),by change q ((x:ℂ)+(τ (⟨x,hx⟩,u):ℂ)*Complex.I)=_;rw [hτeq]⟩
  rcases actual_between_contact_same_side hPC hNo with hFree|⟨k,hStay⟩
  · have hInner:∀x∈C,∀t∈Ioo (H a x) (H b x),q ((x:ℂ)+(t:ℂ)*Complex.I)∉F:=by
      intro x hx t ht hBad
      rcases hBad with hOff|hIsle
      · exact hOff (hAmbient (hGood x hx t ⟨ht.1.le,ht.2.le⟩))
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hIsle
        exact hFree _ (hActual x hx t ht) i hi
    refine Or.inl ⟨hInner,?_⟩
    intro x y hx hy hxy
    have hSub:Icc x y⊆C:=Icc_subset_Icc hx.1 hy.2
    exact actual_continuous_contact_gap_block F W q hq hxy (H a) (H b)
      ((hH a).mono (hSub.trans hBlock)) ((hH b).mono (hSub.trans hBlock))
      (fun s hs=>hAB s (hSub hs))
      (fun s hs=>hGood s (hSub hs))
      (fun s hs=>Or.inr (mem_iUnion.2 ⟨i,hi ⟨s,hSub hs⟩⟩))
      (fun s hs=>Or.inr (mem_iUnion.2 ⟨j,hj ⟨s,hSub hs⟩⟩))
      (fun s hs=>hInner s (hSub hs))
  · exact Or.inr ⟨k,fun x hx t ht=>hStay (hActual x hx t ht)⟩

end GeneralMultibrot.ActualALRegularAdjacentContactBlock
