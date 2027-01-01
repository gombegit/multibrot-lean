/- Exact fixed-end physical homotopy of the selected projected disk
paths. This is stronger than an endpoint-distance statement, and
can be composed with the literal B8 marked arm compatibility. -/
module
public import GeneralMultibrot.ActualB10PathPushBundle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedNoWinding (cat cat_zero cat_one)
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

def SameClass (P:Set ℂ)(g h:ℝ→ℂ):Prop:=
  ∃G:ℝ×ℝ→ℂ,ContinuousOn G (I₁×ˢI₁)∧MapsTo G (I₁×ˢI₁) P∧
    (∀t∈I₁,G (0,t)=g t∧G (1,t)=h t)∧
    (∀s∈I₁,G (s,0)=g 0∧G (s,1)=g 1)

lemma SameClass.refl {P:Set ℂ}{g:ℝ→ℂ}(hc:ContinuousOn g I₁)(hm:MapsTo g I₁ P):
    SameClass P g g:=
  ⟨fun z=>g z.2,hc.comp continuousOn_snd (fun _ hz=>hz.2),
    hm.comp (fun _ hz=>hz.2),by simp,by simp⟩

theorem actual_disk_projection_same_class {P:Set ℂ}{Φ:ℂ→ℂ}{g h:ℝ→ℂ}{u v:ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hm:MapsTo Φ 𝔻 P)
    (hg:Pth 𝔻 u v g)(hh:Pth 𝔻 u v h):
    SameClass P (Φ∘g) (Φ∘h):=by
  let H:=fun z:ℝ×ℝ=>((1-z.1:ℝ):ℂ)*g z.2+(z.1:ℂ)*h z.2
  have hmH:MapsTo H (I₁×ˢI₁) 𝔻:=by
    intro z hz
    have h1:0≤1-z.1:=sub_nonneg.2 hz.1.2
    have h2:0≤z.1:=hz.1.1
    have e:1-z.1+z.1=1:=by ring
    have H':=(convex_ball (0:ℂ) 1) (hg.2.1 hz.2) (hh.2.1 hz.2) h1 h2 e
    simpa[H,Complex.real_smul] using H'
  have hC1:ContinuousOn (fun z:ℝ×ℝ=>g z.2) (I₁×ˢI₁):=hg.1.comp continuousOn_snd (fun _ hz=>hz.2)
  have hC2:ContinuousOn (fun z:ℝ×ℝ=>h z.2) (I₁×ˢI₁):=hh.1.comp continuousOn_snd (fun _ hz=>hz.2)
  have hA:Continuous (fun z:ℝ×ℝ=>((1-z.1:ℝ):ℂ)):=by fun_prop
  have hB:Continuous (fun z:ℝ×ℝ=>(z.1:ℂ)):=by fun_prop
  have hcH:ContinuousOn H (I₁×ˢI₁):=(hA.continuousOn.mul hC1).add (hB.continuousOn.mul hC2)
  refine ⟨Φ∘H,hΦ.comp hcH hmH,hm.comp hmH,fun t ht=>?_,fun s hs=>?_⟩
  · simp[H]
  · simp only [Function.comp_apply,H,hg.2.2.1,hh.2.2.1,hg.2.2.2,hh.2.2.2]
    constructor <;>congr 1 <;>push_cast<;>ring

/-- A straight disk segment belongs to exactly the selected lift,
even when the physical projection is not globally univalent. -/
theorem actual_disk_segment_same_class {P:Set ℂ}{Φ:ℂ→ℂ}{g:ℝ→ℂ}{u v:ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hm:MapsTo Φ 𝔻 P)(hg:Pth 𝔻 u v g):
    SameClass P (Φ∘g) (Φ∘fun t:ℝ=>u+(t:ℂ)*(v-u)):=by
  have hu:u∈𝔻:=hg.2.2.1 ▸ hg.2.1 zero_mem
  have hv:v∈𝔻:=hg.2.2.2 ▸ hg.2.1 one_mem
  exact actual_disk_projection_same_class hΦ hm hg
    ⟨by fun_prop,segment_maps hu hv,by simp,by simp⟩

lemma SameClass.cat {P:Set ℂ}{g g' h h':ℝ→ℂ}
    (hg:SameClass P g g')(hh:SameClass P h h')(he:g 1=h 0):
    SameClass P (cat g h) (cat g' h'):=by
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=hg
  obtain ⟨H,Hc,Hm,He,Hf⟩:=hh
  let F:=fun z:ℝ×ℝ=>if z.2≤1/2 then G (z.1,2*z.2) else H (z.1,2*z.2-1)
  have hL:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2)) (I₁×ˢIcc 0 (1/2)) (I₁×ˢI₁):=by
    intro z hz;exact ⟨hz.1,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have hR:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2-1)) (I₁×ˢIcc (1/2) 1) (I₁×ˢI₁):=by
    intro z hz;exact ⟨hz.1,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have hUnion:I₁×ˢI₁=(I₁×ˢIcc 0 (1/2))∪(I₁×ˢIcc (1/2) 1):=by
    rw[←prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hfc:ContinuousOn F (I₁×ˢI₁):=by
    rw[hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · refine (Gc.comp (by fun_prop) hL).congr (fun z hz=>?_)
      change (if z.2≤1/2 then G (z.1,2*z.2) else H (z.1,2*z.2-1))=G (z.1,2*z.2)
      rw[if_pos hz.2.2]
    · refine (Hc.comp (by fun_prop) hR).congr (fun z hz=>?_)
      rcases hz.2.1.eq_or_lt with h0|h0
      · have e:z.2=1/2:=h0.symm
        dsimp[F]
        rw[e,if_pos le_rfl]
        norm_num
        rw[(Gf _ hz.1).2,(Hf _ hz.1).1,he]
      · change (if z.2≤1/2 then G (z.1,2*z.2) else H (z.1,2*z.2-1))=H (z.1,2*z.2-1)
        rw[if_neg (not_le.2 h0)]
  refine ⟨F,hfc,?_,?_,?_⟩
  · intro z hz
    dsimp[F]
    split_ifs with h0
    · exact Gm ⟨hz.1,⟨by linarith [hz.2.1],by linarith⟩⟩
    · exact Hm ⟨hz.1,⟨by linarith,by linarith [hz.2.2]⟩⟩
  · intro t ht
    by_cases h0:t≤1/2
    · simp only [F,UnboundedNoWinding.cat,h0,ite_true]
      exact Ge _ ⟨by linarith [ht.1],by linarith⟩
    · simp only [F,UnboundedNoWinding.cat,h0,ite_false]
      exact He _ ⟨by linarith,by linarith [ht.2]⟩
  · intro s hs
    constructor
    · simpa [F,UnboundedNoWinding.cat] using (Gf s hs).1
    · norm_num [F,UnboundedNoWinding.cat]
      exact (Hf s hs).2

end GeneralMultibrot.ActualB10BoundedPathClass
