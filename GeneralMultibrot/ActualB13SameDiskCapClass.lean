/- Relative class of TWO physical B8 arms in the same actual disk.
The projected loop is exactly the selected cap class whenever
its endpoints and the common mark are the literal chosen lift
points. This uses convex interpolation before projection and
requires NO global injectivity of the physical projection. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassOperations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 1800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

def FullPath (O:Set ℂ)(a b:ℂ)(g:ℝ→ℂ):Prop:=
  ContinuousOn g I₁∧MapsTo g I₁ O∧g 0=a∧g 1=b

theorem join_continuous {g h:ℝ→ℂ}(hg:ContinuousOn g I₁)(hh:ContinuousOn h I₁)
    (he:g 1=h 0):ContinuousOn (join g h) I₁:=by
  have hL:ContinuousOn (fun t:ℝ=>g (2*t)) (Icc 0 (1/2)):=
    hg.comp (by fun_prop) (fun t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩)
  have hR:ContinuousOn (fun t:ℝ=>h (2*t-1)) (Icc (1/2) 1):=
    hh.comp (by fun_prop) (fun t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩)
  have hU:I₁=Icc 0 (1/2)∪Icc (1/2) 1:=(Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw[hU]
  refine ContinuousOn.union_of_isClosed (hL.congr ?_) (hR.congr ?_) isClosed_Icc isClosed_Icc
  · intro t ht;exact if_pos ht.2
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw[←h];norm_num[join,he]
    · exact if_neg (not_le.2 h)

theorem FullPath.cat {O:Set ℂ}{a b c:ℂ}{g h:ℝ→ℂ}
    (G:FullPath O a b g)(H:FullPath O b c h):FullPath O a c (join g h):=by
  refine ⟨join_continuous G.1 H.1 (G.2.2.2.trans H.2.2.1.symm),?_,?_,?_⟩
  · intro t ht
    unfold join
    split_ifs with h
    · exact G.2.1 ⟨by linarith[ht.1],by linarith⟩
    · exact H.2.1 ⟨by linarith,by linarith[ht.2]⟩
  · rw[join_zero,G.2.2.1]
  · rw[join_one,H.2.2.2]

theorem FullPath.reverse {O:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath O a b g):FullPath O b a (reversePath g):=by
  have hM:MapsTo (fun t:ℝ=>1-t) I₁ I₁:=fun t ht=>
    ⟨by linarith[ht.2],by linarith[ht.1]⟩
  refine ⟨G.1.comp (by fun_prop) hM,G.2.1.comp hM,?_,?_⟩
  · simpa[reversePath] using G.2.2.2
  · simpa[reversePath] using G.2.2.1

theorem FullPath.refl_class {O:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath O a b g):Lnd O g g:=
  Lnd.refl G.1 (G.2.1.mono_left landed_sub)

theorem actual_convex_projection_class {O V:Set ℂ}{Φ:ℂ→ℂ}{g h:ℝ→ℂ}{a b:ℂ}
    (hV:Convex ℝ V)(hΦ:ContinuousOn Φ V)(hMaps:MapsTo Φ V O)
    (G:FullPath V a b g)(H:FullPath V a b h):
    Lnd O (Φ∘g) (Φ∘h):=by
  let F:=fun z:ℝ×ℝ=>((1-z.1:ℝ):ℂ)*g z.2+(z.1:ℂ)*h z.2
  have hM:MapsTo F (I₁×ˢI₁) V:=by
    intro z hz
    have h1:0≤1-z.1:=sub_nonneg.2 hz.1.2
    have h2:0≤z.1:=hz.1.1
    have he:1-z.1+z.1=1:=by ring
    simpa[F,Complex.real_smul] using hV (G.2.1 hz.2) (H.2.1 hz.2) h1 h2 he
  have hC1:ContinuousOn (fun z:ℝ×ℝ=>g z.2) (I₁×ˢI₁):=G.1.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have hC2:ContinuousOn (fun z:ℝ×ℝ=>h z.2) (I₁×ˢI₁):=H.1.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have hA:Continuous (fun z:ℝ×ℝ=>((1-z.1:ℝ):ℂ)):=by fun_prop
  have hB:Continuous (fun z:ℝ×ℝ=>(z.1:ℂ)):=by fun_prop
  have hC:ContinuousOn F (I₁×ˢI₁):=(hA.continuousOn.mul hC1).add (hB.continuousOn.mul hC2)
  refine ⟨Φ∘F,hΦ.comp hC hM,(hMaps.comp hM).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht;simp[F]
  · intro s hs
    simp only[Function.comp_apply,F,G.2.2.1,H.2.2.1,G.2.2.2,H.2.2.2]
    constructor <;> congr 1 <;> push_cast <;> ring

/-- The two genuine arms to the same lifted basepoint are
homotopic to the original actual cap. This is the raw relative
loop equality used before any high-ray transport, rather than
an assumed winding-number comparison. -/
theorem actual_same_disk_arms_cap_class {O:Set ℂ}{Φ:ℂ→ℂ}{g h cap:ℝ→ℂ}{u v w:ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hMap:MapsTo Φ 𝔻 O)
    (G:FullPath 𝔻 u w g)(H:FullPath 𝔻 v w h)(C:FullPath 𝔻 u v cap):
    Lnd O (join (Φ∘g) (reversePath (Φ∘h))) (Φ∘cap):=by
  have A:=actual_convex_projection_class (convex_ball (0:ℂ) 1) hΦ hMap
    (G.cat H.reverse) C
  refine A.congr ?_ (fun _ _=>rfl)
  intro t ht
  by_cases e:t≤1/2
  · simp only[Function.comp_apply,join,if_pos e]
  · simp only[Function.comp_apply,join,if_neg e,reversePath]

/-- The same literal cap can be compared to arbitrary two
reselected paths having its exact chosen disk endpoints. -/
theorem actual_same_disk_cap_reselection {O:Set ℂ}{Φ:ℂ→ℂ}{g h:ℝ→ℂ}{u v:ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hMap:MapsTo Φ 𝔻 O)(G:FullPath 𝔻 u v g)(H:FullPath 𝔻 u v h):
    Lnd O (Φ∘g) (Φ∘h):=
  actual_convex_projection_class (convex_ball (0:ℂ) 1) hΦ hMap G H

end GeneralMultibrot.ActualB13LandedPathClass
