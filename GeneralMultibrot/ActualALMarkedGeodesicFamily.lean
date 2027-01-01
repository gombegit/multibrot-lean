/- Fixed horizontal geodesic family on the SAME actual model
surface, derived from simple disjoint-or-equal proper
representatives and one coherent safe ordinary pick. The
analytic source width is never asserted on this model.
Reconstructed source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALMarkedPathNonlink
public import GeneralMultibrot.ActualALCompletedGeneralHPMarkedRep
public import GeneralMultibrot.ActualALIncreasingAccessibleSelection

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualALIncreasingAccessibleSelection
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

/-- Exact all-deck nonlink yields simple physical geodesics and
every two physical geodesic traces are disjoint or identical. -/
theorem actual_AL_geodesics_from_deck_nonlink {ι κ:Type*}{Y:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(base:ι)
    (A:κ→PickedHPArc H base)
    (hN:∀i j,∀D:HPDeck (P base) (h base),HPNonlinked
      (D.phase (A i).a) (D.phase (A i).b) (A j).a (A j).b):
    (∀i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (A i).a (A i).b))∧
      ∀i j,Disjoint (physicalHP (P base) (h base) ''hpGeodesic (A i).a (A i).b)
        (physicalHP (P base) (h base) ''hpGeodesic (A j).a (A j).b)∨
      (physicalHP (P base) (h base) ''hpGeodesic (A i).a (A i).b)=
        (physicalHP (P base) (h base) ''hpGeodesic (A j).a (A j).b):=by
  let f:=physicalHP (P base) (h base)
  have hSingle(i:κ):InjOn f (hpGeodesic (A i).a (A i).b):=by
    let R:Unit→PickedHPArc H base:=fun _=>A i
    have hN' (u v:Unit)(T T':ℂ→ℂ)(L:Lift (P base) (P base) (h base) (h base) T T')
        (a b c d:ℝ)(M:Mob (h base) (h base) T a b c d):=
      hN i i (⟨T,T',L,a,b,c,d,M⟩:HPDeck (P base) (h base))
    exact (actual_simultaneous_geodesic_representatives H base R hN'
      (fun u v huv=>False.elim (huv (Subsingleton.elim _ _)))).1 ()
  refine ⟨hSingle,?_⟩
  intro i j
  by_cases hDis:Disjoint (f '' hpGeodesic (A i).a (A i).b) (f '' hpGeodesic (A j).a (A j).b)
  · exact Or.inl hDis
  right
  obtain ⟨z,⟨v,hv,hvz⟩,⟨w,hw,hwz⟩⟩:=not_disjoint_iff.mp hDis
  have he:P base (sl (h base) v)=P base (sl (h base) w):=hvz.trans hwz.symm
  obtain ⟨T,T',a,b,c,d,L,M,hM,hh,hPres,hFree⟩:=actual_hp_deck_between (H.af base) hv.1 hw.1 he
  let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
  have ha:=HPDeck.phase_den (A i).left D
  have hb:=HPDeck.phase_den (A i).right D
  have hNew:w∈hpGeodesic (D.phase (A i).a) (D.phase (A i).b):=by
    rw [←hh]
    exact actual_realMobius_geodesic D.det_pos ha hb hv
  have hSame:HPEndsSame (D.phase (A i).a) (D.phase (A i).b) (A j).a (A j).b:=by
    by_contra hNo
    exact disjoint_left.1 (hpGeodesic_unlinked_any (D.phase_ne (A i).ord.ne ha hb)
      (A j).ord.ne (hN i j D) hNo) hNew hw
  have hGeo:D.map '' hpGeodesic (A i).a (A i).b=hpGeodesic (A j).a (A j).b:=by
    rw [D.map_geodesic (A i).ord ha hb]
    rcases hSame with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,hpGeodesic_symm]
  change f '' hpGeodesic (A i).a (A i).b=f '' hpGeodesic (A j).a (A j).b
  rw [←hGeo,image_image]
  exact image_congr (fun z hz=>(D.preserves (H.pos base) hz.1).symm)

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

theorem IntrinsicMarkedPair.picked_ne {x:IntrinsicClass P h b}
    (J:IntrinsicMarkedPair H num r hr hm base x)(Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm)):
    J.first.picked Q≠J.last.picked Q:=fun he=>disjoint_left.1 J.separate
      (J.first.picked_mem Q) (he.symm ▸ J.last.picked_mem Q)

def pickedMarkedArc {x:IntrinsicClass P h b}
    (J:IntrinsicMarkedPair H num r hr hm base x)(Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm)):
    PickedHPArc H base:=
  if hs:J.first.picked Q<J.last.picked Q then
    ⟨J.first.picked Q,J.last.picked Q,hs,J.first.pickedPoint Q,J.last.pickedPoint Q⟩
  else
    ⟨J.last.picked Q,J.first.picked Q,lt_of_le_of_ne (le_of_not_gt hs) (IntrinsicMarkedPair.picked_ne H num r hr hm base J Q).symm,
      J.last.pickedPoint Q,J.first.pickedPoint Q⟩

theorem picked_marked_arc_trace {x:IntrinsicClass P h b}
    (J:IntrinsicMarkedPair H num r hr hm base x)(Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm)):
    hpGeodesic (pickedMarkedArc H num r hr hm base J Q).a (pickedMarkedArc H num r hr hm base J Q).b=
      hpGeodesic (J.first.picked Q) (J.last.picked Q):=by
  unfold pickedMarkedArc
  split_ifs <;> simp [hpGeodesic_symm]

/-- One fixed true model family, retaining each original oriented
class and its actual marked sides and completed geometric
representative. No wider-than-five premise on the model. -/
structure FixedHorizontalFamily (F:Finset (IntrinsicClass P h b)) (Bad:Set ℂ) where
  Q:OrdinarySidePick (actualIncreasingSidePartition num r hr hm)
  land:∀i s,∃z∉Bad,Tendsto (fun t:ℝ=>P i ((Q.pick i s:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 z)
  J:∀x:↥F,IntrinsicMarkedPair H num r hr hm base x.val
  simple:∀x,InjOn (physicalHP (P base) (h base))
    (hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q))
  disj:∀x y,Disjoint (physicalHP (P base) (h base) ''hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q))
      (physicalHP (P base) (h base) ''hpGeodesic ((J y).first.picked Q) ((J y).last.picked Q))∨
    (physicalHP (P base) (h base) ''hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q))=
      (physicalHP (P base) (h base) ''hpGeodesic ((J y).first.picked Q) ((J y).last.picked Q))
  a:↥F→ℂ
  c:↥F→ℂ
  aSafe:∀x,a x∉Bad
  cSafe:∀x,c x∉Bad
  C:∀x:↥F,CompletedGeneralHPPath H ((J x).first.pickedPoint Q) ((J x).last.pickedPoint Q) (a x) (c x)
  rep:∀x:↥F,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x.val (C x).γ.toContinuousMap

theorem actual_AL_fixed_horizontal_family
    (hY:IsBounded Y)(F:Finset (IntrinsicClass P h b))
    (hEss:∀x∈F,EssentialMarkedPair num r x)
    (δ:↥F→C(I,ℂ))(hRep:∀x:↥F,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x.val (δ x))
    (hI:∀x,InjOn (δ x) (Ioo (0:I) 1))(h₀:∀x,δ x 0∉Y)(h₁:∀x,δ x 1∉Y)
    (hDis:∀x y,Disjoint (δ x '' Ioo (0:I) 1) (δ y '' Ioo (0:I) 1)∨
      δ x '' Ioo (0:I) 1=δ y '' Ioo (0:I) 1)
    {Bad:Set ℂ}(hBad:Bad.Finite):
    Nonempty (FixedHorizontalFamily H num r hr hm base F Bad):=by
  classical
  let J:=fun x:↥F=>Classical.choice (actual_AL_intrinsic_marked_pair H num r hr hm base
      x.val (δ x) (hRep x) (hEss x.val x.property))
  obtain ⟨Q,hPick⟩:=actual_AL_increasing_accessible_safe_selection H hY num r hr hm (Bad:=fun _=>Bad) (fun _=>hBad)
  have hPaths:∀x:↥F,∃u∈(J x).first.ideal,∃v∈(J x).last.ideal,∃ω:Path (u:ℂ) (v:ℂ),
      (∀t∈Ioo (0:I) 1,ω t∈upperHP)∧
      ∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (ω t)=δ x t:=by
    intro x
    exact actual_AL_marked_pair_test_path H num r hr hm base (J x) (fun t z=>z=δ x t)
      ((actual_intrinsic_proper_test_path_iff (paddedLo num r) (paddedHi num r) x.val (δ x)).2 (hRep x))
  choose u hu v hv ω hω hωP using hPaths
  let R:=fun x:↥F=>pickedMarkedArc H num r hr hm base (J x) Q
  have hNon:∀x y:↥F,∀D:HPDeck (P base) (h base),HPNonlinked
      (D.phase (R x).a) (D.phase (R x).b) (R y).a (R y).b:=by
    intro x y D
    have hn:=actual_AL_marked_pair_deck_nonlink H Q (J x).first (J x).last (J y).first (J y).last
      (J x).separate (J y).separate (hu x) (hv x) (hu y) (hv y) (ω x) (ω y) (hω x) (hω y)
      (δ x) (δ y) (hI x) (hI y) (h₀ x) (h₁ x) (h₀ y) (h₁ y) (hωP x) (hωP y) (hDis x y) D
    dsimp [R,pickedMarkedArc]
    split_ifs <;> simpa [HPNonlinked,min_comm,max_comm] using hn
  have hGeos:=actual_AL_geodesics_from_deck_nonlink H base R hNon
  have hTr:∀x:↥F,hpGeodesic (R x).a (R x).b=hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q):=
    fun x=>picked_marked_arc_trace H num r hr hm base (J x) Q
  have hSimple:∀x:↥F,InjOn (physicalHP (P base) (h base)) (hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q)):=by
    intro x;rw [←hTr x];exact hGeos.1 x
  have hDis':∀x y:↥F,Disjoint (physicalHP (P base) (h base) ''hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q))
      (physicalHP (P base) (h base) ''hpGeodesic ((J y).first.picked Q) ((J y).last.picked Q))∨
      (physicalHP (P base) (h base) ''hpGeodesic ((J x).first.picked Q) ((J x).last.picked Q))=
      (physicalHP (P base) (h base) ''hpGeodesic ((J y).first.picked Q) ((J y).last.picked Q)):=by
    intro x y;simpa only [hTr] using hGeos.2 x y
  have hC:∀x:↥F,∃a c:ℂ,a∉Bad∧c∉Bad∧Nonempty
      (CompletedGeneralHPPath H ((J x).first.pickedPoint Q) ((J x).last.pickedPoint Q) a c):=by
    intro x
    obtain ⟨a,ha,ha'⟩:=(J x).first.picked_radial_landing_safe Q hPick
    obtain ⟨c,hc,hc'⟩:=(J x).last.picked_radial_landing_safe Q hPick
    exact ⟨a,c,ha,hc,actual_AL_completed_general_HP_path H _ _ hY
      (IntrinsicMarkedPair.picked_ne H num r hr hm base (J x) Q) (hSimple x) ha' hc'⟩
  choose a c ha hc hC' using hC
  let C:=fun x=>Classical.choice (hC' x)
  exact ⟨⟨Q,hPick,J,hSimple,hDis',a,c,ha,hc,C,
    fun x=>actual_AL_completed_general_HP_marked_rep H num r hr hm base (J x) Q (C x)⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
