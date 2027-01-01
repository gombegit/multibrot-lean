/- Actual finite disjoint Jordan-island surface is a continuous
retract of the genuine plane punctured at one chosen interior center
per removed island. Hence its fundamental group has at most their
number of generators. All radial clamps act only inside their own
physical closed disk (or outside the outer disk). -/
module
public import GeneralMultibrot.ActualJordanRadialRetraction
public import GeneralMultibrot.RoutePunctB

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualJordanRadialRetraction GeneralMultibrot.ActualPlanarLevelArch
namespace GeneralMultibrot.ActualPlanarSurfaceRank
set_option maxHeartbeats 7000000

/-- Exact actual punctured-plane rank bound for a closed Jordan
outer disk with finitely many disjoint Jordan interiors removed.
No polygonal replacement or assumed boundary homotopy. -/
theorem actual_planar_jordan_surface_rank {ι:Type} {V:Set ℂ} {K:ι→Set ℂ}
    (D0:DiskCoordinates V) (D:∀i,DiskCoordinates (K i))
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (J:Finset ι):
    Gen J.card ↥(closure V\⋃i∈J,K i):=by
  classical
  let P:Finset ℂ:=J.image (fun i=>(D i).center)
  let X:Set ℂ:=(P:Set ℂ)ᶜ
  let S:Set ℂ:=closure V\⋃i∈J,K i
  have hP(z:ℂ):z∈(P:Set ℂ)↔∃i∈J,(D i).center=z:=Finset.mem_image
  have hSX:S⊆X:=by
    intro z hz hp
    obtain ⟨i,hi,he⟩:=(hP z).1 hp
    exact hz.2 (mem_iUnion₂.2 ⟨i,hi,he ▸ (D i).center_inside⟩)
  have hCentV(i:ι):(D i).center∈V:=hNest i (subset_closure (D i).center_inside)
  have hOuterX:MapsTo D0.outerClamp X X:=by
    intro z hz hp
    obtain ⟨i,hi,he⟩:=(hP _).1 hp
    by_cases h:z∈closure V
    · rw [D0.outerClamp_fix h] at he
      exact hz ((hP z).2 ⟨i,hi,he⟩)
    · have hfr:=D0.outerClamp_frontier h
      rw [hV.isOpen.frontier_eq] at hfr
      exact hfr.2 (he ▸ hCentV i)
  have hInnerX(i:ι)(hi:i∈J):MapsTo (D i).innerClamp X X:=by
    intro z hz hp
    have hne:z≠(D i).center:=fun he=>hz ((hP z).2 ⟨i,hi,he.symm⟩)
    obtain ⟨l,hl,he⟩:=(hP _).1 hp
    by_cases h:z∈K i
    · have hfr: (D i).innerClamp z∈frontier (K i):=(D i).innerClamp_frontier h hne
      by_cases hli:l=i
      · subst l;exact (D i).innerClamp_outside hne (he ▸ (D i).center_inside)
      · exact disjoint_left.1 (hDis hli) (subset_closure ((D l).center_inside)) (he.symm ▸ frontier_subset_closure hfr)
    · rw [(D i).innerClamp_fix h] at he
      exact hz ((hP z).2 ⟨l,hl,he⟩)
  have hInnerV(i:ι)(hi:i∈J)(z:ℂ)(hz:z∈X)(hV':z∈closure V):(D i).innerClamp z∈closure V:=by
    by_cases h:z∈K i
    · have hne:z≠(D i).center:=fun he=>hz ((hP z).2 ⟨i,hi,he.symm⟩)
      exact subset_closure (hNest i (frontier_subset_closure ((D i).innerClamp_frontier h hne)))
    · rw [(D i).innerClamp_fix h];exact hV'
  have hInnerOther(i l:ι)(hi:i∈J)(hil:i≠l)(z:ℂ)(hz:z∈X)(hOut:z∉K l):(D i).innerClamp z∉K l:=by
    by_cases h:z∈K i
    · have hne:z≠(D i).center:=fun he=>hz ((hP z).2 ⟨i,hi,he.symm⟩)
      have hfr:=frontier_subset_closure ((D i).innerClamp_frontier h hne)
      exact fun hn=>disjoint_left.1 (hDis hil) hfr (subset_closure hn)
    · rwa [(D i).innerClamp_fix h]
  have hPush(F:Finset ι)(hF:F⊆J):∃r:ℂ→ℂ,ContinuousOn r X∧MapsTo r X X∧
      MapsTo r X (closure V)∧(∀z∈X,∀i∈F,r z∉K i)∧EqOn r id S:=by
    induction F using Finset.induction_on with
    | empty=>
      refine ⟨D0.outerClamp,D0.outerClamp_continuous.continuousOn,hOuterX,
        fun z _=>D0.outerClamp_closed z,by simp,fun z hz=>D0.outerClamp_fix hz.1⟩
    | @insert i F hi ih=>
      have hiJ:i∈J:=hF (Finset.mem_insert_self _ _)
      obtain ⟨r,hr,hRX,hRV,hOut,hFix⟩:=ih (fun j hj=>hF (Finset.mem_insert_of_mem hj))
      let r':ℂ→ℂ:=(D i).innerClamp∘r
      have hn(z:ℂ)(hz:z∈X):r z≠(D i).center:=fun he=>hRX hz ((hP _).2 ⟨i,hiJ,he.symm⟩)
      refine ⟨r', (D i).innerClamp_continuousOn.comp hr (fun z hz=>hn z hz),
        (hInnerX i hiJ).comp hRX,fun z hz=>hInnerV i hiJ _ (hRX hz) (hRV hz),?_,?_⟩
      · intro z hz l hl
        rcases Finset.mem_insert.1 hl with he|hl
        · subst l;exact (D i).innerClamp_outside (hn _ hz)
        · exact hInnerOther i l hiJ (fun he=>hi (he.symm ▸ hl)) _ (hRX hz) (hOut _ hz _ hl)
      · intro z hz
        have hzi:z∉K i:=fun h=>hz.2 (mem_iUnion₂.2 ⟨i,hiJ,h⟩)
        change (D i).innerClamp (r z)=z
        rw [hFix hz];exact (D i).innerClamp_fix hzi
  obtain ⟨r,hr,hRX,hRV,hOut,hFix⟩:=hPush J subset_rfl
  have hR:MapsTo r X S:=by
    intro z hz
    refine ⟨hRV hz,?_⟩
    intro hh
    obtain ⟨i,hi,he⟩:=mem_iUnion₂.1 hh
    exact hOut _ hz _ hi he
  have hSn:S.Nonempty:=by
    obtain ⟨z,hz⟩:=hV.isJordanCurve_frontier.nonempty
    rw [hV.isOpen.frontier_eq] at hz
    refine ⟨z,hz.1,?_⟩
    intro hh
    obtain ⟨i,hi,he⟩:=mem_iUnion₂.1 hh
    exact hz.2 (hNest i (subset_closure he))
  haveI:Nonempty S:=hSn.to_subtype
  let f:C(↥X,↥S):=⟨fun x=>⟨r x,hR x.2⟩,(hr.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _⟩
  let g:C(↥S,↥X):=⟨fun x=>⟨x,hSX x.2⟩,continuous_subtype_val.subtype_mk _⟩
  have he:f.comp g=ContinuousMap.id S:=by ext x;exact congrArg (fun z:ℂ=>z) (hFix x.2)
  have hCard:(P:Set ℂ).encard≤J.card:=by
    rw [Set.encard_coe_eq_coe_finsetCard];exact_mod_cast Finset.card_image_le
  have hGen:Gen J.card ↥X:=GeneralMultibrot.RoutePunct.gen_plane hCard
  apply GeneralMultibrot.RoutePunct.gen_htpy f g ?_ hGen
  rw [he];exact ContinuousMap.Homotopy.refl _

end GeneralMultibrot.ActualPlanarSurfaceRank
