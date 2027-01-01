/- Pure real-order part of actual standard line avoidance.
The two horizontal entire ideal intervals are disjoint.
The near vertical entire ideal interval may coincide with
one of them; the far vertical interval is outer and hence
disjoint from both. Moving either vertical endpoint within
its own true entire interval cannot separate the two
horizontal whole collars if the original proper lifts did
not intersect. In the shared interval case choose a new
horizontal mark on the desired side of the new endpoint.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALWholeOrdinaryIntervals
public import GeneralMultibrot.CanonicalSimultaneousGeodesics

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

def hpBetween (x y z:ℝ):Prop:=z∈Ioo (min x y) (max x y)

theorem actual_AL_nonlinked_between {a b x y:ℝ}
    (ha:a≠x∧a≠y)(hb:b≠x∧b≠y)(h:HPNonlinked x y a b):
    hpBetween x y a↔hpBetween x y b:=by
  have outside {l u z:ℝ} (hl:z≠l)(hu:z≠u)(hNot:¬(l<z∧z<u)):
      z<l∨u<z:=by
    rcases lt_or_gt_of_ne hl with hz|hz
    · exact Or.inl hz
    · rcases lt_or_gt_of_ne hu with hw|hw
      · exact False.elim (hNot ⟨hz,hw⟩)
      · exact Or.inr hw
  have sorted (l u:ℝ)(ha:a≠l∧a≠u)(hb:b≠l∧b≠u)
      (h:¬(l<min a b∧min a b<u∧u<max a b)∧
          ¬(min a b<l∧l<max a b∧max a b<u)):
      (l<a∧a<u)↔(l<b∧b<u):=by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab,max_eq_right hab] at h
      constructor
      · intro hA
        by_contra hB
        rcases outside hb.1 hb.2 hB with hB|hB
        · linarith [hA.1]
        · exact h.1 ⟨hA.1,hA.2,hB⟩
      · intro hB
        by_contra hA
        rcases outside ha.1 ha.2 hA with hA|hA
        · exact h.2 ⟨hA,hB.1,hB.2⟩
        · linarith [hB.2]
    · rw [min_eq_right hba,max_eq_left hba] at h
      constructor
      · intro hA
        by_contra hB
        rcases outside hb.1 hb.2 hB with hB|hB
        · exact h.2 ⟨hB,hA.1,hA.2⟩
        · linarith [hA.2]
      · intro hB
        by_contra hA
        rcases outside ha.1 ha.2 hA with hA|hA
        · linarith [hB.1]
        · exact h.1 ⟨hB.1,hB.2,hA⟩
  simp only [HPNonlinked] at h
  simp only [hpBetween,mem_Ioo]
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy] at h ⊢
    exact sorted x y ha hb h
  · rw [min_eq_right hyx,max_eq_left hyx] at h ⊢
    exact sorted y x ⟨ha.2,ha.1⟩ ⟨hb.2,hb.1⟩ h

theorem actual_AL_disjoint_interval_order {I J:Set ℝ}(hI:Convex ℝ I)(hJ:Convex ℝ J)
    (hD:Disjoint I J){x x' y:ℝ}(hx:x∈I)(hx':x'∈I)(hy:y∈J):
    x<y↔x'<y:=by
  have hN:x≠y:=fun he=>disjoint_left.1 hD (he ▸ hx) hy
  have hN':x'≠y:=fun he=>disjoint_left.1 hD (he ▸ hx') hy
  constructor
  · intro h;by_contra! hp
    have hyI:y∈I:=hI.ordConnected.out hx hx' ⟨h.le,hp⟩
    exact disjoint_left.1 hD hyI hy
  · intro h;by_contra! hp
    have hyI:y∈I:=hI.ordConnected.out hx' hx ⟨h.le,hp⟩
    exact disjoint_left.1 hD hyI hy

theorem actual_AL_point_near_shared_endpoint {I:Set ℝ}(hI:IsOpen I)
    {x y:ℝ}(hx:x∈I)(hne:x≠y)(want:Prop):
    ∃a∈I,(a≠x∧a≠y)∧(hpBetween x y a↔want):=by
  classical
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.mp (hI.mem_nhds hx)
  let e:=min (ε/2) (|x-y|/2)
  have he:0<e:=lt_min (half_pos hε) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  have heε:e<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hexy : e < |x-y| :=(min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne)))
  have hm₁:x+e∈I:=hBall (by rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos he];exact heε)
  have hm₂:x-e∈I:=hBall (by rw [Metric.mem_ball,Real.dist_eq,show x-e-x= -e by ring,abs_neg,abs_of_pos he];exact heε)
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · rw [abs_of_neg (sub_neg.mpr hxy)] at hexy
    by_cases h:want
    · refine ⟨x+e,hm₁,⟨by linarith,by linarith⟩,?_⟩
      simp only [hpBetween,min_eq_left hxy.le,max_eq_right hxy.le,mem_Ioo]
      exact ⟨fun _=>h,fun _=>⟨by linarith,by linarith⟩⟩
    · refine ⟨x-e,hm₂,⟨by linarith,by linarith⟩,?_⟩
      simp only [hpBetween,min_eq_left hxy.le,max_eq_right hxy.le,mem_Ioo]
      exact ⟨fun hz=>False.elim (by linarith [hz.1]),fun hw=>False.elim (h hw)⟩
  · rw [abs_of_pos (sub_pos.mpr hyx)] at hexy
    by_cases h:want
    · refine ⟨x-e,hm₂,⟨by linarith,by linarith⟩,?_⟩
      simp only [hpBetween,min_eq_right hyx.le,max_eq_left hyx.le,mem_Ioo]
      exact ⟨fun _=>h,fun _=>⟨by linarith,by linarith⟩⟩
    · refine ⟨x+e,hm₁,⟨by linarith,by linarith⟩,?_⟩
      simp only [hpBetween,min_eq_right hyx.le,max_eq_left hyx.le,mem_Ioo]
      exact ⟨fun hz=>False.elim (by linarith [hz.2]),fun hw=>False.elim (h hw)⟩

theorem actual_AL_whole_interval_nonseparation {I J U V:Set ℝ}
    (hI:Convex ℝ I)(hJ:Convex ℝ J)(hU:Convex ℝ U)(hV:Convex ℝ V)
    (hUo:IsOpen U)(hIJ:Disjoint I J)(hUV:Disjoint U V)
    (hIV:Disjoint I V)(hJV:Disjoint J V)
    (hIU:Disjoint I U∨I=U)(hJU:Disjoint J U∨J=U)
    {a b xg yg x y:ℝ}(ha:a∈I)(hb:b∈J)(hxg:xg∈U)(hyg:yg∈V)(hx:x∈U)(hy:y∈V)
    (hN:HPNonlinked xg yg a b):
    ∃a'∈I,∃b'∈J,(a'≠x∧a'≠y)∧(b'≠x∧b'≠y)∧
      (hpBetween x y a'↔hpBetween x y b'):=by
  have hxy:x≠y:=fun he=>disjoint_left.1 hUV (he ▸ hx) hy
  rcases hIU with hIU|rfl
  · rcases hJU with hJU|rfl
    · have hax:a≠x:=fun he=>disjoint_left.1 hIU (he ▸ ha) hx
      have hay:a≠y:=fun he=>disjoint_left.1 hIV (he ▸ ha) hy
      have hbx:b≠x:=fun he=>disjoint_left.1 hJU (he ▸ hb) hx
      have hby:b≠y:=fun he=>disjoint_left.1 hJV (he ▸ hb) hy
      have hag:a≠xg:=fun he=>disjoint_left.1 hIU (he ▸ ha) hxg
      have hayg:a≠yg:=fun he=>disjoint_left.1 hIV (he ▸ ha) hyg
      have hbg:b≠xg:=fun he=>disjoint_left.1 hJU (he ▸ hb) hxg
      have hbyg:b≠yg:=fun he=>disjoint_left.1 hJV (he ▸ hb) hyg
      have hOld:=actual_AL_nonlinked_between ⟨hag,hayg⟩ ⟨hbg,hbyg⟩ hN
      have h1:xg<a↔x<a:=actual_AL_disjoint_interval_order hU hI hIU.symm hxg hx ha
      have h2:yg<a↔y<a:=actual_AL_disjoint_interval_order hV hI hIV.symm hyg hy ha
      have h3:xg<b↔x<b:=actual_AL_disjoint_interval_order hU hJ hJU.symm hxg hx hb
      have h4:yg<b↔y<b:=actual_AL_disjoint_interval_order hV hJ hJV.symm hyg hy hb
      have hBtw(z:ℝ)(h1:xg<z↔x<z)(h2:yg<z↔y<z)
          (h3:z≠xg)(h4:z≠yg)(h5:z≠x)(h6:z≠y):
          hpBetween xg yg z↔hpBetween x y z:=by
        simp only [hpBetween,mem_Ioo,min_lt_iff,lt_max_iff]
        have hh1:z<xg↔z<x:=by
          constructor
          · intro hz
            rcases lt_or_gt_of_ne h5 with hz'|hz'
            · exact hz'
            · exact False.elim ((not_lt_of_gt hz) (h1.mpr hz'))
          · intro hz
            rcases lt_or_gt_of_ne h3 with hz'|hz'
            · exact hz'
            · exact False.elim ((not_lt_of_gt hz) (h1.mp hz'))
        have hh2:z<yg↔z<y:=by
          constructor
          · intro hz
            rcases lt_or_gt_of_ne h6 with hz'|hz'
            · exact hz'
            · exact False.elim ((not_lt_of_gt hz) (h2.mpr hz'))
          · intro hz
            rcases lt_or_gt_of_ne h4 with hz'|hz'
            · exact hz'
            · exact False.elim ((not_lt_of_gt hz) (h2.mp hz'))
        rw [h1,h2,hh1,hh2]
      exact ⟨a,ha,b,hb,⟨hax,hay⟩,⟨hbx,hby⟩,
        (hBtw a h1 h2 hag hayg hax hay).symm.trans (hOld.trans (hBtw b h3 h4 hbg hbyg hbx hby))⟩
    · have hax:a≠x:=fun he=>disjoint_left.1 hIU (he ▸ ha) hx
      have hay:a≠y:=fun he=>disjoint_left.1 hIV (he ▸ ha) hy
      obtain ⟨b',hb',hNe,hBtw⟩:=actual_AL_point_near_shared_endpoint hUo hx hxy (hpBetween x y a)
      exact ⟨a,ha,b',hb',⟨hax,hay⟩,hNe,hBtw.symm⟩
  · rcases hJU with hJU|rfl
    · have hbx:b≠x:=fun he=>disjoint_left.1 hJU (he ▸ hb) hx
      have hby:b≠y:=fun he=>disjoint_left.1 hJV (he ▸ hb) hy
      obtain ⟨a',ha',hNe,hBtw⟩:=actual_AL_point_near_shared_endpoint hUo hx hxy (hpBetween x y b)
      exact ⟨a',ha',b,hb,hNe,⟨hbx,hby⟩,hBtw⟩
    · exact False.elim (disjoint_left.1 hIJ hx hx)

end GeneralMultibrot.ActualALMeasuredSelection
