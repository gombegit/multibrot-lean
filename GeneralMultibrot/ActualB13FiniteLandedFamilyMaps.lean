/- Exact finite-horizon B14 class upgrade. Two genuine physical
orientation-preserving maps carrying all finite marks and the
same complete proper landed reference family have the same
induced FULL loop map, provided the target π₁ is residually
nilpotent. The actual source rank bound is the existing finite
punctured-plane theorem. No agreement on other initial paths or
generator basis of arbitrary access meridians is presumed. -/
module
public import GeneralMultibrot.ActualB13PeripheralLndMapAgreement
public import GeneralMultibrot.RoutePunctB
public import GeneralMultibrot.ActualB13LandedAccessTorsor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_finite_mark_punctured_ball {n:ℕ}{x:Fin n→ℂ}(hInj:Injective x)(i:Fin n):
    ∃r:ℝ,0<r∧ball (x i) r\{x i}⊆(range x)ᶜ∧∀j≠i,x j∉ball (x i) r:=by
  let P:=range x\{x i}
  have hP:P.Finite:=(finite_range x).subset sdiff_subset
  have hO:IsOpen Pᶜ:=hP.isClosed.isOpen_compl
  have hi:x i∈Pᶜ:=fun h=>h.2 (mem_singleton _)
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 hO (x i) hi
  refine ⟨r,hr,?_,?_⟩
  · intro z hz he
    exact hBall hz.1 ⟨he,hz.2⟩
  · intro j hj hz
    exact hBall hz ⟨mem_range_self j,fun he=>hj (hInj (mem_singleton_iff.1 he))⟩

theorem actual_finite_landed_family_maps_agree {n:ℕ}
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    {p p':ℂ}(hp:p∉range x)(hp':p'∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (g:Fin n→ℝ→ℂ)(hG:∀i,LandedPath (range x)ᶜ p (x i) (g i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hResidual:∀z:FundamentalGroup ↥((range y)ᶜ) ⟨p',hp'⟩,
      (∀k:ℕ,z∈(⊤:Subgroup (FundamentalGroup ↥((range y)ᶜ) ⟨p',hp'⟩)).lowerCentralSeries k)→z=1):
    F.induced=J.induced:=by
  let O:=(range x)ᶜ
  let O':=(range y)ᶜ
  have hData(i:Fin n):∃m:ℝ→ℂ,FullPath O p p m∧
      (∀j,wind m (x j)=if i=j then 1 else 0)∧
      Lnd O' (F.F∘m) (J.F∘m):=by
    obtain ⟨r,hr,hB,hXout⟩:=actual_finite_mark_punctured_ball hX i
    obtain ⟨r',hr',hB',_⟩:=actual_finite_mark_punctured_ball hY i
    obtain ⟨δ,hδ,hFδ⟩:=Metric.continuousAt_iff.1 (F.continuous.continuousAt (x:=x i)) r' hr'
    obtain ⟨η,hη,hJη⟩:=Metric.continuousAt_iff.1 (J.continuous.continuousAt (x:=x i)) r' hr'
    let ε:=min r (min δ η)
    have hε:0<ε:=lt_min hr (lt_min hδ hη)
    have hεr:ε≤r:=min_le_left _ _
    have hεδ:ε≤δ:=(min_le_right _ _).trans (min_le_left _ _)
    have hεη:ε≤η:=(min_le_right _ _).trans (min_le_right _ _)
    have hSmallF:MapsTo F.F (ball (x i) ε) (ball (F.F (x i)) r'):=fun z hz=>
      hFδ ((mem_ball.1 hz).trans_le hεδ)
    have hSmallJ:MapsTo J.F (ball (x i) ε) (ball (J.F (x i)) r'):=fun z hz=>
      hJη ((mem_ball.1 hz).trans_le hεη)
    have hBε:ball (x i) ε\{x i}⊆O:=fun z hz=>hB ⟨ball_subset_ball hεr hz.1,hz.2⟩
    have hB'F:ball (F.F (x i)) r'\{F.F (x i)}⊆O':=by rw[hFx];exact hB'
    have hEq:F.F (x i)=J.F (x i):=(hFx i).trans (hJx i).symm
    obtain ⟨u,hu,hu₁,hgu,hClass⟩:=actual_two_maps_landed_meridian_agree hF hJ
      F.maps J.maps (hG i) (fun h=>h (mem_range_self i))
      (by rw[hFx];exact fun h=>h (mem_range_self i)) hEq (hRef i)
      hε hr' hBε hB'F hSmallF hSmallJ
    let m:=accessMeridian (x i) (g i) u
    let s:=fun t:ℝ=>g i (u*t)
    have hM:MapsTo (fun t:ℝ=>u*t) I₁ I₀:=fun t ht=>
      ⟨mul_nonneg hu.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hu.le).trans_lt (by simpa using hu₁)⟩
    have S:FullPath O p (g i u) s:=
      ⟨(hG i).1.comp (by fun_prop) (fun t ht=>landed_sub (hM ht)),
        (hG i).2.1.comp hM,by simp[s,(hG i).2.2.1],by simp[s]⟩
    obtain ⟨C,_⟩:=actual_unit_meridian_path hgu
    have C':FullPath O (g i u) (g i u) (unitMeridian (x i) (g i u)):=
      ⟨C.1,C.2.1.mono_right hBε,C.2.2⟩
    have P:FullPath O p p m:=S.cat (C'.cat S.reverse)
    refine ⟨m,P,?_,hClass⟩
    intro j
    have hOut:x j=x i∨x j∉ball (x i) ε:=by
      by_cases h:j=i
      · exact Or.inl (congrArg x h)
      · exact Or.inr (fun hz=>hXout j h (ball_subset_ball hεr hz))
    have he:=actual_access_meridian_winding_column (hG i) (x:=x j)
      (fun hp=>hp (mem_range_self j)) hu hu₁ hBε hgu hOut
    change wind m (x j)=_
    rw[he]
    by_cases h:i=j
    · cases h;simp
    · have hn:x j≠x i:=fun e=>h (hX e).symm
      simp[h,hn]
  choose m hM hCol hClass using hData
  have hRank:Gen n O:=GeneralMultibrot.RoutePunct.gen_plane
    (P:=range x) (by rw[hX.encard_range];simp)
  exact actual_based_complement_induced_equal_of_meridians F J hRank x
    (fun i h=>h (mem_range_self i)) m hM hCol hClass hResidual


/-- Actual B14 upgrade: F and the uniform metric comparison J
agree on the actual metric reference family g. F also matches
the desired true forward family e. The conclusion transfers e
to J, keeping its true E-step property independent of metric
reference classes. No gap omitted before the forward step or
additional metric cost from the arbitrary word is needed. -/
theorem actual_finite_landed_true_family_upgrade {n:ℕ}
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    {p p':ℂ}(hp:p∉range x)(hp':p'∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (g e e':Fin n→ℝ→ℂ)(hG:∀i,LandedPath (range x)ᶜ p (x i) (g i))
    (hE:∀i,LandedPath (range x)ᶜ p (x i) (e i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hTrue:∀i,Lnd (range y)ᶜ (F.F∘e i) (e' i))
    (hResidual:∀z:FundamentalGroup ↥((range y)ᶜ) ⟨p',hp'⟩,
      (∀k:ℕ,z∈(⊤:Subgroup (FundamentalGroup ↥((range y)ᶜ) ⟨p',hp'⟩)).lowerCentralSeries k)→z=1):
    ∀i,Lnd (range y)ᶜ (J.F∘e i) (e' i):=by
  have hEq:=actual_finite_landed_family_maps_agree x y hX hY hp hp' F J hF hJ hFx hJx
    g hG hRef hResidual
  intro i
  obtain ⟨ε,hε,hB,_⟩:=actual_finite_mark_punctured_ball hX i
  obtain ⟨L,hL,hClass⟩:=actual_landed_access_difference_loop (hE i) (hG i)
    (fun h=>h (mem_range_self i)) hε hB
  have hLoop:=actual_based_complement_full_loop_agreement F J hEq hL
  have hEclass:=actual_landed_access_transport_from_loop_agreement F.continuous J.continuous
    F.maps J.maps (hE i) (hG i) hL hClass hLoop (hRef i)
  exact hEclass.symm.trans (hTrue i)


end GeneralMultibrot.ActualNormalizedFilledEnd
