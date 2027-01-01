/- Simultaneous finite ordinal contact registry on one physical window.
Every pair of neighboring ranks is a literal same-source gap. The
entire word of hole labels is fixed on the block, and each ordinal is
either wholly one interior island or yields a joint proper homotopy.
-/
module
public import GeneralMultibrot.ActualALRegularAdjacentContactBlock
@[expose] public section
noncomputable section
open Set Complex Topology
open scoped unitInterval
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALRegularAdjacentContactBlock
open GeneralMultibrot.ActualALRegularContactSideConstancy
namespace GeneralMultibrot.ActualALWholeOrdinalGapBlock
set_option maxHeartbeats 1000000
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)

theorem actual_whole_ordinal_gap_block {ι:Type}{n:ℕ}
    (A:Arch ℂ ι)(q:ℂ→ℂ){u₀ u₁ l r:ℝ}
    (hq:ContinuousOn q (Icc u₀ u₁ ×ℂ Icc l r))
    (hAmbient:MapsTo q (Icc u₀ u₁ ×ℂ Icc l r) A.W)
    (V:Set ℝ)(H:Fin n→ℝ→ℝ)(hH:∀j,ContinuousOn (H j) V)
    (x₀:ℝ)(hOrd:∀x∈V,StrictMono (fun j=>H j x))
    (hExact:∀x∈V,∀y:ℝ,((x:ℂ)+(y:ℂ)*Complex.I∈Icc u₀ u₁ ×ℂ Icc l r∧
      ∃i,q ((x:ℂ)+(y:ℂ)*Complex.I)∈A.isle i\A.intr i)↔∃j:Fin n,H j x=y)
    {xL xR:ℝ}(hL:xL≤x₀)(hR:x₀≤xR)(hB:Icc xL xR⊆V):
    let F:Set ℂ:=A.Wᶜ∪⋃i,A.isle i
    (∃e:Fin n→ι,∀j x,x∈Icc xL xR→q ((x:ℂ)+(H j x:ℂ)*Complex.I)∈A.isle (e j))∧
    ∀(k:ℕ)(hk:k+1<n),
    let a:Fin n:=⟨k,by omega⟩
    let b:Fin n:=⟨k+1,hk⟩
    (((∀x∈Icc xL xR,∀t∈Ioo (H a x) (H b x),q ((x:ℂ)+(t:ℂ)*Complex.I)∉F)∧
      ∀x y:ℝ,x∈Icc xL xR→y∈Icc xL xR→x≤y→
        ∃G:unitInterval×J₀→↥(Fᶜ),IsProperMap G∧
          (∀s:J₀,(G (0,s):ℂ)=q ((x:ℂ)+((H a x+(s:ℝ)*(H b x-H a x)):ℂ)*Complex.I))∧
          ∀s:J₀,(G (1,s):ℂ)=q ((y:ℂ)+((H a y+(s:ℝ)*(H b y-H a y)):ℂ)*Complex.I))∨
      ∃i,∀x∈Icc xL xR,∀t∈Ioo (H a x) (H b x),q ((x:ℂ)+(t:ℂ)*Complex.I)∈A.intr i):=by
  classical
  have hx₀:x₀∈Icc xL xR:=⟨hL,hR⟩
  let C:=Icc xL xR
  let W:=Icc u₀ u₁ ×ℂ Icc l r
  letI:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hEnd(j:Fin n)(x:C):((x.val:ℂ)+(H j x.val:ℂ)*Complex.I)∈W∧
      ∃i,q ((x.val:ℂ)+(H j x.val:ℂ)*Complex.I)∈A.isle i\A.intr i:=
    (hExact x.val (hB x.property) (H j x.val)).2 ⟨j,rfl⟩
  have hLabel(j:Fin n):∃i,∀x:C,q ((x.val:ℂ)+(H j x.val:ℂ)*Complex.I)∈A.isle i:=by
    let p:C→ℂ:=fun x=>q ((x.val:ℂ)+(H j x.val:ℂ)*Complex.I)
    have hHc:Continuous (fun x:C=>H j x.val):=
      continuousOn_iff_continuous_domRestrict.1 ((hH j).mono hB)
    have hPc:Continuous p:=hq.comp_continuous
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).add
        ((Complex.continuous_ofReal.comp hHc).mul_const Complex.I))
      (fun x=>(hEnd j x).1)
    obtain ⟨i,hi,_⟩:=(hEnd j ⟨x₀,hx₀⟩).2
    have hAll:∀z∈range p,∃i,z∈A.isle i:=by
      rintro z ⟨x,rfl⟩
      obtain ⟨i,hi,_⟩:=(hEnd j x).2
      exact ⟨i,hi⟩
    have hMeet:(range p∩A.isle i).Nonempty:=⟨p ⟨x₀,hx₀⟩,mem_range_self _,hi⟩
    exact ⟨i,fun x=>actual_contact_closed_island_constant (isPreconnected_range hPc) hAll hMeet (mem_range_self x)⟩
  choose e he using hLabel
  refine ⟨⟨e,fun j x hx=>he j ⟨x,hx⟩⟩,?_⟩
  intro k hk
  let a:Fin n:=⟨k,by omega⟩
  let b:Fin n:=⟨k+1,hk⟩
  have hab:H a x₀<H b x₀:=hOrd x₀ (hB hx₀) (by change k<k+1;omega)
  have hAdj:∀j,j≠a→j≠b→H j x₀<H a x₀∨H b x₀<H j x₀:=by
    intro j hja hjb
    have hja':j.val≠k:=fun h=>hja (Fin.ext h)
    have hjb':j.val≠k+1:=fun h=>hjb (Fin.ext h)
    by_cases hj:j.val<k
    · exact Or.inl (hOrd x₀ (hB hx₀) hj)
    · exact Or.inr (hOrd x₀ (hB hx₀) (show b<j from by change k+1<j.val;omega))
  have hOrder:∀x∈V,∀i j,H i x₀<H j x₀→H i x<H j x:=by
    intro x hx i j hij
    have hRank:i<j:=(hOrd x₀ (hB hx₀)).lt_iff_lt.1 hij
    exact hOrd x hx hRank
  exact (actual_regular_adjacent_contact_block A q hq hAmbient V H hH x₀ a b hab
    hOrder hAdj hExact hL hR hB).2
end GeneralMultibrot.ActualALWholeOrdinalGapBlock
