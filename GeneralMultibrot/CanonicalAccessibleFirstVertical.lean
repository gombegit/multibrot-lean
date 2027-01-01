/-
Private general-degree Multibrot. Actual first vertical avoidance
with genuinely accessible endpoints; the selected inner endpoint is
either the original candidate or the same physical landing of an
existing horizontal endpoint. This preserves forbidden-tip avoidance
when all chosen candidates and horizontal endpoints avoid those tips.
-/
module
public import GeneralMultibrot.CanonicalActualFirstVertical
public import GeneralMultibrot.CanonicalAccessibleGeodesicLanding

@[expose] public section
open Set Filter Topology Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
  {H : Sys Y N P h} {base : ι}

/-- Accessibility and physical endpoint provenance of actual AL 6.2. -/
theorem actual_accessible_first_vertical_class {κ : Type*} [Finite κ] (H : Sys Y N P h) {base : ι}
    (R : κ→PickedHPArc H base) {out : ι} (hEnd : ∀ i,(R i).left.e≠out∧(R i).right.e≠out)
    (hY : IsBounded Y)
    (hLand : ∀ i,
      (∃ l : ℂ,Tendsto (fun t : ℝ=>P (R i).left.e (((R i).left.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l)) ∧
      (∃ l : ℂ,Tendsto (fun t : ℝ=>P (R i).right.e (((R i).right.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l)))
    (hSep : ∀ e w,w∈Y→Disjoint (N e) (𝓝 w))
    (hInj : ∀ i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (R i).a (R i).b))
    (hDis : Pairwise (fun i j=>Disjoint (physicalHP (P base) (h base) ''hpGeodesic (R i).a (R i).b)
      (physicalHP (P base) (h base) ''hpGeodesic (R j).a (R j).b)))
    {x y : ℝ} (m : HPOrdinaryPoint H base x) (hx : m.e=out)
    (n : HPOrdinaryPoint H base y) (hy : n.e≠out) {l r : ℂ}
    (hmLand : Tendsto (fun t : ℝ=>P m.e ((m.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))
    (hnLand : Tendsto (fun t : ℝ=>P n.e ((n.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 r)) :
    ∃ u : ℝ,∃ v : HPOrdinaryPoint H base u,∃ r' : ℂ,v.e≠out∧x≠u∧
      Disjoint (physicalHP (P base) (h base) ''hpGeodesic x u)
        (⋃ i,physicalHP (P base) (h base) ''hpGeodesic (R i).a (R i).b) ∧
      Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic x u] (x:ℂ)) (𝓝 l) ∧
      Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic x u] (u:ℂ)) (𝓝 r') ∧
      (r'=r ∨ ∃ i, Tendsto (fun t : ℝ=>P (R i).left.e (((R i).left.mark:ℂ)+t*I))
        (𝓝[>] 0) (𝓝 r') ∨ Tendsto (fun t : ℝ=>P (R i).right.e (((R i).right.mark:ℂ)+t*I))
        (𝓝[>] 0) (𝓝 r')) := by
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

  have hl := actual_accessible_geodesic_landing H hY hu' m hmLand
  rcases hu with he|⟨p,hp,rfl⟩
  · subst u
    have hr := actual_accessible_geodesic_landing H hY hu'.symm n hnLand
    rw [hpGeodesic_symm] at hr
    exact ⟨y,n,r,hy,hu',hP,hl,hr,Or.inl rfl⟩
  · obtain ⟨i,D,rfl⟩ := hp
    let a := HPDeck.markPoint (R i).left D
    let b := HPDeck.markPoint (R i).right D
    obtain ⟨⟨l',hl'⟩,⟨r',hr'⟩⟩ := hLand i
    rcases le_total (D.phase (R i).a) (D.phase (R i).b) with he|he
    · rw [min_eq_left he] at *
      have hWith : Tendsto (fun t : ℝ=>P a.e ((a.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l') := hl'
      have h := actual_accessible_geodesic_landing H hY hu'.symm a hWith
      rw [hpGeodesic_symm] at h
      exact ⟨_,a,l',(hEnd i).1,hu',hP,hl,h,Or.inr ⟨i,Or.inl hl'⟩⟩
    · rw [min_eq_right he] at *
      have hWith : Tendsto (fun t : ℝ=>P b.e ((b.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 r') := hr'
      have h := actual_accessible_geodesic_landing H hY hu'.symm b hWith
      rw [hpGeodesic_symm] at h
      exact ⟨_,b,r',(hEnd i).2,hu',hP,hl,h,Or.inr ⟨i,Or.inr hr'⟩⟩

end GeneralMultibrot.CanonicalIdeal
