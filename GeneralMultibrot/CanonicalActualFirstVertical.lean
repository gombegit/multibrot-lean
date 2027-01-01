/-
Private general-degree Multibrot. AL 6.2 on genuine marked physical
domains: construct a proper vertical class avoiding every member of
the simultaneous finite horizontal geodesic family. Relative closedness,
all physical lifts and the ordinary-end gap are derived, not assumed.
-/
module
public import GeneralMultibrot.CanonicalActualObstacleLifts

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
  {H : Sys Y N P h} {base : ι}

def physicalHP (P : ℂ→ℂ) (h : ℝ) : ℂ→ℂ := P∘sl h

lemma physicalHP_cont (H : Sys Y N P h) (base : ι) :
    ContinuousOn (physicalHP (P base) (h base)) upperHP :=
  (H.af base).diff.continuousOn.comp (sl_diff _).continuousOn (sl_maps (H.pos _))

lemma physicalHP_maps (H : Sys Y N P h) (base : ι) :
    MapsTo (physicalHP (P base) (h base)) upperHP Y :=
  (H.af base).maps.comp (sl_maps (H.pos _))

/-- Each actual proper geodesic image is relatively closed in the
punctured physical domain. Endpoint accumulation in a different
physical end is excluded by the true proper endpoint filters. -/
theorem actual_proper_geodesic_rel_closed (H : Sys Y N P h) (base : ι)
    (hSep : ∀ e w, w∈Y→Disjoint (N e) (𝓝 w)) (R : PickedHPArc H base)
    {w : ℂ} (hw : w∈Y)
    (hc : w∈closure (physicalHP (P base) (h base) '' hpGeodesic R.a R.b)) :
    w∈physicalHP (P base) (h base) '' hpGeodesic R.a R.b := by
  obtain ⟨γ,hγ,himg⟩ := actual_hp_path_any R.ord.ne
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp hc
  let F := physicalHP (P base) (h base)
  have hex : ∀ n : ℕ,∃ t∈Ioo (0:I) 1,F (γ t)=s n := by
    intro n
    obtain ⟨z,hz,he⟩ := hs n
    obtain ⟨t,ht,htz⟩ := (show z∈γ '' Ioo (0:I) 1 from himg.symm ▸ hz)
    exact ⟨t,ht,(congrArg F htz).trans he⟩
  choose t ht he using hex
  obtain ⟨u,_,φ,hφ,hT⟩ := isCompact_univ.tendsto_subseq (x:=t) (fun _=>mem_univ _)
  have hγlim : Tendsto (fun n=>γ (t (φ n))) atTop (𝓝[upperHP] (γ u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨γ.continuous.continuousAt.tendsto.comp hT,
      Eventually.of_forall fun n=>(hγ _ (ht _)).1⟩
  have hFlim : Tendsto (fun n=>F (γ (t (φ n)))) atTop (𝓝 w) := by
    have ht := hlim.comp hφ.tendsto_atTop
    exact ht.congr (fun n=>(he _).symm)
  have notend {x : ℝ} (m : HPOrdinaryPoint H base x) (heq : γ u=(x:ℂ)) : False := by
    rw [heq] at hγlim
    obtain ⟨O,hO,V,hV,hD⟩ := Filter.disjoint_iff.mp (hSep m.e w hw)
    have ev₁ := hγlim.eventually (m.physical_approach hO)
    have ev₂ := hFlim.eventually hV
    obtain ⟨n,hn,hn'⟩ := (ev₁.and ev₂).exists
    exact disjoint_left.mp hD hn hn'
  have hu0 : u≠0 := fun he=>notend R.left (by rw [he,γ.source])
  have hu1 : u≠1 := fun he=>notend R.right (by rw [he,γ.target])
  have hu : u∈Ioo (0:I) 1 :=
    ⟨lt_of_le_of_ne (unitInterval.nonneg u) hu0.symm,lt_of_le_of_ne (unitInterval.le_one u) hu1⟩
  have hP := (physicalHP_cont H base (γ u) (hγ _ hu).1).tendsto.comp hγlim
  exact ⟨γ u,hγ _ hu,tendsto_nhds_unique hP hFlim⟩

/-- Any two values of the chosen ordinary real end coordinate have the
same physical end; no other end has an ordinary point in the interval
between those values. -/
theorem actual_ordinary_open_interval (H : Sys Y N P h) {x : ℝ}
    (m : HPOrdinaryPoint H base x) :
    ∃ ε>0,∀ y∈Ioo (x-ε) (x+ε),
      ∀ m' : HPOrdinaryPoint H base y,m'.e=m.e := by
  let f := hpEndMark H m.L
  have hx : f m.mark=x := hpEndMark_unique H m.L _ _ m.lim
  have hmono := (hpEndMark_order H m.L).2
  have hcont := (hpEndMark_order H m.L).1
  let a := f (m.mark-1)
  let b := f (m.mark+1)
  have ha : a<x := by rw [←hx];exact hmono (by linarith)
  have hb : x<b := by rw [←hx];exact hmono (by linarith)
  let ε := min (x-a) (b-x)/2
  have hε : 0<ε := half_pos (lt_min (by linarith) (by linarith))
  refine ⟨ε,hε,?_⟩
  intro y hy m'
  have heL : ε≤x-a := (half_le_self (lt_min (by linarith) (by linarith)).le).trans (min_le_left _ _)
  have heR : ε≤b-x := (half_le_self (lt_min (by linarith) (by linarith)).le).trans (min_le_right _ _)
  have hy' : y∈Ioo a b := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have he : f '' Ioo (m.mark-1) (m.mark+1)=Ioo a b := hcont.image_Ioo_of_strictMono hmono
  obtain ⟨v,_,hv⟩ := (show y∈f '' Ioo (m.mark-1) (m.mark+1) from he.symm ▸ hy')
  let q : HPOrdinaryPoint H base y := ⟨m.e,m.T,m.T',m.L,v,
    by rw [←hv];exact (hpEndOrdinaryPoint H m.L v).nz,
    by rw [←hv];exact (hpEndOrdinaryPoint H m.L v).lim⟩
  have eq : m'.e=q.e := (actual_shared_HP_ordinary_point H m' q).1
  simpa [q] using eq

/-- Every unordered real endpoint pair is represented with sorted labels. -/
lemma hpGeo_sorted (a b : ℝ) : hpGeodesic a b=hpGeodesic (min a b) (max a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,hpGeodesic_symm]

def actualObstaclePairs {κ : Type*} (R : κ→PickedHPArc H base) : Set (ℝ×ℝ) :=
  {p|∃ (i : κ) (D : HPDeck (P base) (h base)),p=
    (min (D.phase (R i).a) (D.phase (R i).b),max (D.phase (R i).a) (D.phase (R i).b))}

lemma actual_obstacle_order {κ : Type*} (R : κ→PickedHPArc H base) :
    ∀ p∈actualObstaclePairs R,p.1<p.2 := by
  rintro p ⟨i,D,rfl⟩
  exact min_lt_max.mpr (D.phase_ne (R i).ord.ne (HPDeck.phase_den (R i).left D) (HPDeck.phase_den (R i).right D))

/-- The actual complete preimage of the finite projected horizontal
family consists of exactly the true deck-transformed geodesics. -/
theorem actual_obstacle_preimage {κ : Type*} (H : Sys Y N P h) {base : ι}
    (R : κ→PickedHPArc H base) :
    hpObstacle (actualObstaclePairs R)=upperHP∩(physicalHP (P base) (h base))⁻¹'
      (⋃ i,physicalHP (P base) (h base) '' hpGeodesic (R i).a (R i).b) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p,⟨i,D,rfl⟩,hP⟩ := mem_iUnion₂.mp hz
    have e := D.map_geodesic (R i).ord (HPDeck.phase_den (R i).left D) (HPDeck.phase_den (R i).right D)
    rw [hpGeo_sorted (D.phase (R i).a) (D.phase (R i).b)] at e
    obtain ⟨w,hw,rfl⟩ := (show z∈D.map ''hpGeodesic (R i).a (R i).b from e.symm ▸ hP)
    exact ⟨D.maps hw.1,mem_iUnion.mpr ⟨i,w,hw,(D.preserves (H.pos _) hw.1).symm⟩⟩
  · rintro ⟨hz,hQ⟩
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hQ
    obtain ⟨T,T',a,b,c,d,L,M,_,hMap,_,_⟩ := actual_hp_deck_between (H.af base) hw.1 hz he
    let D : HPDeck (P base) (h base) := ⟨T,T',L,a,b,c,d,M⟩
    let p := (min (D.phase (R i).a) (D.phase (R i).b),max (D.phase (R i).a) (D.phase (R i).b))
    refine mem_iUnion₂.mpr ⟨p,⟨i,D,rfl⟩,?_⟩
    have hh := actual_realMobius_geodesic D.det_pos (HPDeck.phase_den (R i).left D)
      (HPDeck.phase_den (R i).right D) hw
    change D.map w∈hpGeodesic (D.phase (R i).a) (D.phase (R i).b) at hh
    rw [hpGeo_sorted (D.phase (R i).a) (D.phase (R i).b)] at hh
    exact hMap ▸ hh

/-- Ordinary endpoints of every actual obstacle are actual ordinary
marks of the same respective physical ends as its original class. -/
theorem actual_obstacle_endpoints {κ : Type*} (R : κ→PickedHPArc H base)
    {out : ι} (hEnd : ∀ i,(R i).left.e≠out∧(R i).right.e≠out) :
    ∀ p∈actualObstaclePairs R,
      (∃ m : HPOrdinaryPoint H base p.1,m.e≠out) ∧
      (∃ m : HPOrdinaryPoint H base p.2,m.e≠out) := by
  rintro p ⟨i,D,rfl⟩
  let m := HPDeck.markPoint (R i).left D
  let n := HPDeck.markPoint (R i).right D
  have he : m.e≠out := hEnd i |>.1
  have hf : n.e≠out := hEnd i |>.2
  rcases le_total (D.phase (R i).a) (D.phase (R i).b) with ho|ho
  · rw [min_eq_left ho,max_eq_right ho]
    exact ⟨⟨m,he⟩,⟨n,hf⟩⟩
  · rw [min_eq_right ho,max_eq_left ho]
    exact ⟨⟨n,hf⟩,⟨m,he⟩⟩

/-- Actual AL first vertical class, after simultaneous proper horizontal
representatives. Its endpoint is an ordinary mark of a genuine inner
end and its whole physical image is disjoint from the horizontal
families. No assumed accessibility of physical continuum points. -/
theorem actual_first_vertical_class {κ : Type*} [Finite κ] (H : Sys Y N P h) {base : ι}
    (R : κ→PickedHPArc H base) {out : ι} (hEnd : ∀ i,(R i).left.e≠out∧(R i).right.e≠out)
    (hSep : ∀ e w,w∈Y→Disjoint (N e) (𝓝 w))
    (hInj : ∀ i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (R i).a (R i).b))
    (hDis : Pairwise (fun i j=>Disjoint (physicalHP (P base) (h base) ''hpGeodesic (R i).a (R i).b)
      (physicalHP (P base) (h base) ''hpGeodesic (R j).a (R j).b)))
    {x y : ℝ} (m : HPOrdinaryPoint H base x) (hx : m.e=out)
    (n : HPOrdinaryPoint H base y) (hy : n.e≠out) :
    ∃ u : ℝ,∃ v : HPOrdinaryPoint H base u,v.e≠out∧x≠u∧
      Disjoint (physicalHP (P base) (h base) ''hpGeodesic x u)
        (⋃ i,physicalHP (P base) (h base) ''hpGeodesic (R i).a (R i).b) := by
  let A := actualObstaclePairs R
  let F := physicalHP (P base) (h base)
  let G := ⋃ i,F ''hpGeodesic (R i).a (R i).b
  have hA := actual_obstacle_order R
  have hEnds := actual_obstacle_endpoints R hEnd
  have hPre : hpObstacle A=upperHP∩F⁻¹'G := actual_obstacle_preimage H R
  have hxy : x≠y := by
    intro he
    subst y
    exact hy ((actual_shared_HP_ordinary_point H n m).1.trans hx)
  obtain ⟨ε,hε,hNear⟩ := actual_ordinary_open_interval H m
  have hGap : ∀ p∈A,p.1∉Ioo (x-ε) (x+ε)∧p.2∉Ioo (x-ε) (x+ε) := by
    intro p hp
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := hEnds p hp
    exact ⟨fun he=>hv ((hNear _ he v).trans hx),fun he=>hw ((hNear _ he w).trans hx)⟩
  have hAlift : ∀ p∈A,∀ q∈A,p=q∨Disjoint (hpGeodesic p.1 p.2) (hpGeodesic q.1 q.2) := by
    intro p hp q hq
    have hpOrd := hA p hp
    have hqOrd := hA q hq
    obtain ⟨i,D,hpEq⟩ := hp
    obtain ⟨j,E,hqEq⟩ := hq
    have hD : D.map ''hpGeodesic (R i).a (R i).b=hpGeodesic p.1 p.2 := by
      rw [hpEq];exact (D.map_geodesic (R i).ord (HPDeck.phase_den (R i).left D) (HPDeck.phase_den (R i).right D)).trans (hpGeo_sorted _ _)
    have hE : E.map ''hpGeodesic (R j).a (R j).b=hpGeodesic q.1 q.2 := by
      rw [hqEq];exact (E.map_geodesic (R j).ord (HPDeck.phase_den (R j).left E) (HPDeck.phase_den (R j).right E)).trans (hpGeo_sorted _ _)
    rcases actual_lifted_geodesics_disjoint_or_equal H R hInj hDis i j D E with he|he
    · rw [hD,hE] at he
      have hh := congrArg (fun Z : Set ℂ=>Complex.re '' Z) he
      rw [hpGeo_re_image hpOrd,hpGeo_re_image hqOrd] at hh
      apply Or.inl (Prod.ext ?_ ?_)
      · have e := congrArg sInf hh;simpa [csInf_Ioo hpOrd,csInf_Ioo hqOrd] using e
      · have e := congrArg sSup hh;simpa [csSup_Ioo hpOrd,csSup_Ioo hqOrd] using e
    · rw [hD,hE] at he;exact Or.inr he
  have hClosed : ∀ z∈upperHP,z∈closure (hpObstacle A)→z∈hpObstacle A := by
    intro z hz hc
    have hc' : F z∈closure (F '' hpObstacle A) := mem_closure_image
      ((physicalHP_cont H base z hz).continuousAt ((isOpen_lt continuous_const continuous_im).mem_nhds hz)) hc
    have hsub : F ''hpObstacle A⊆G := by rintro w ⟨v,hv,rfl⟩;rw [hPre] at hv;exact hv.2
    have hCG := closure_mono hsub hc'
    change F z∈closure (⋃ i,F ''hpGeodesic (R i).a (R i).b) at hCG
    rw [closure_iUnion_of_finite] at hCG
    obtain ⟨i,hi⟩ := mem_iUnion.mp hCG
    have hfz := physicalHP_maps H base hz
    have hm := actual_proper_geodesic_rel_closed H base hSep (R i) hfz hi
    rw [hPre]
    exact ⟨hz,mem_iUnion.mpr ⟨i,hm⟩⟩
  obtain ⟨u,hu,hu',hVert⟩ := actual_first_vertical_geodesic hε hxy hA hGap hAlift hClosed
  have hP : Disjoint (F ''hpGeodesic x u) G := by
    rw [disjoint_left]
    rintro w ⟨z,hz,rfl⟩ hw
    apply disjoint_left.mp hVert hz
    rw [hPre]
    exact ⟨hz.1,hw⟩
  rcases hu with he|⟨p,hp,rfl⟩
  · subst u;exact ⟨y,n,hy,hu',hP⟩
  · obtain ⟨v,hv⟩ := (hEnds p hp).1
    exact ⟨p.1,v,hv,hu',hP⟩

end GeneralMultibrot.CanonicalIdeal
