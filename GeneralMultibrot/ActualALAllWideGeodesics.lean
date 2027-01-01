/- The complete finite intrinsic wide family may include the
SAME physical unoriented class twice. For every ordered class,
retain its exact pair and chosen proper representatives. Actual
physical geodesics are simple and disjoint OR equal, not
necessarily pairwise disjoint for repeated orientations.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.CanonicalAccessibleWideRepresentatives
public import GeneralMultibrot.CanonicalActualObstacleLifts

@[expose] public section
open Set Filter Topology Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1900000

theorem actual_all_wide_geodesics {ι κ:Type*}{Y:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(hY:IsBounded Y)
    {Q:MarkedSidePartition ι}{base:ι}(K:OrdinarySidePick Q)
    (R:κ→WideMarkedSideClass H Q base)
    (hLand:∀e s,∃l:ℂ,Tendsto (fun t:ℝ=>P e ((K.pick e s:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l)):
    let A:=fun i=>pickedWideArc K (R i)
    (∀i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (A i).a (A i).b))∧
      (∀i j,
        Disjoint (physicalHP (P base) (h base) '' hpGeodesic (A i).a (A i).b)
          (physicalHP (P base) (h base) '' hpGeodesic (A j).a (A j).b)∨
        (physicalHP (P base) (h base) '' hpGeodesic (A i).a (A i).b)=
          (physicalHP (P base) (h base) '' hpGeodesic (A j).a (A j).b))∧
      ∀i,∃l r:ℂ,
        Tendsto (physicalHP (P base) (h base))
          (𝓝[hpGeodesic (A i).a (A i).b] ((A i).a:ℂ)) (𝓝 l)∧
        Tendsto (physicalHP (P base) (h base))
          (𝓝[hpGeodesic (A i).a (A i).b] ((A i).b:ℂ)) (𝓝 r):=by
  dsimp only
  let A:=fun i=>pickedWideArc K (R i)
  let f:=physicalHP (P base) (h base)
  have hSingle(i:κ):=
    actual_simultaneous_accessible_wide_representatives H hY K (fun _:Unit=>R i) hLand
      (fun u v huv _ _ _ _=>False.elim (huv (Subsingleton.elim u v)))
  refine ⟨fun i=>(hSingle i).1 (),?_,fun i=>(hSingle i).2.2 ()⟩
  intro i j
  by_cases hDis:Disjoint (f '' hpGeodesic (A i).a (A i).b) (f '' hpGeodesic (A j).a (A j).b)
  · exact Or.inl hDis
  right
  obtain ⟨p,⟨z,hz,hzp⟩,⟨w,hw,hwp⟩⟩:=not_disjoint_iff.mp hDis
  have he:P base (sl (h base) z)=P base (sl (h base) w):=hzp.trans hwp.symm
  obtain ⟨T,T',a,b,c,d,L,M,hM,hh,hPres,hFree⟩:=
    actual_hp_deck_between (H.af base) hz.1 hw.1 he
  let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
  have ha:=HPDeck.phase_den (A i).left D
  have hb:=HPDeck.phase_den (A i).right D
  have hNew:w∈hpGeodesic (D.phase (A i).a) (D.phase (A i).b):=by
    rw [←hh]
    exact actual_realMobius_geodesic D.det_pos ha hb hz
  have hSame:HPEndsSame (D.phase (A i).a) (D.phase (A i).b) (A j).a (A j).b:=by
    by_contra hNo
    have hN:=actual_wide_picked_deck_nonlinked K (R i) (R j) L M
    exact disjoint_left.1 (hpGeodesic_unlinked_any (D.phase_ne (A i).ord.ne ha hb)
      (A j).ord.ne hN hNo) hNew hw
  have hGeo:D.map '' hpGeodesic (A i).a (A i).b=hpGeodesic (A j).a (A j).b:=by
    rw [D.map_geodesic (A i).ord ha hb]
    rcases hSame with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,hpGeodesic_symm]
  change f '' hpGeodesic (A i).a (A i).b=f '' hpGeodesic (A j).a (A j).b
  rw [←hGeo,image_image]
  exact image_congr (fun z hz=>(D.preserves (H.pos base) hz.1).symm)

end GeneralMultibrot.CanonicalIdeal
