/- The genuine bounded path-class metric used in B10. A bound applies
to every lift in every actual universal cover of the specified open
piece. In particular a different winding class is never substituted. -/
module
public import GeneralMultibrot.UnboundedDiskMetric
public import GeneralMultibrot.UnboundedNoWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.UnboundedNoWinding (cat cat_zero cat_one cat_cont)
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 1800000

local notation "I₁" => Icc (0:ℝ) 1
local notation "𝔻" => ball (0:ℂ) 1

def Pth (O:Set ℂ)(a b:ℂ)(γ:ℝ→ℂ):Prop:=
  ContinuousOn γ I₁∧MapsTo γ I₁ O∧γ 0=a∧γ 1=b

def LiftPath (p:ℂ→ℂ)(γ:ℝ→ℂ)(f:ℝ→ℂ):Prop:=
  ContinuousOn f I₁∧MapsTo f I₁ 𝔻∧∀t∈I₁,p (f t)=γ t

def Bp (O:Set ℂ)(L:ℝ)(γ:ℝ→ℂ):Prop:=
  ContinuousOn γ I₁∧MapsTo γ I₁ O∧
    ∀(p:ℂ→ℂ),Univ O p→∀f:ℝ→ℂ,LiftPath p γ f→dd (f 0) (f 1)≤L

def Br (Φ:ℂ→ℂ)(O:Set ℂ)(L:ℝ)(a b:ℂ):Prop:=
  ∃g:ℝ→ℂ,Pth 𝔻 a b g∧Bp O L (Φ∘g)

lemma zero_mem : (0:ℝ)∈I₁:=⟨le_rfl,zero_le_one⟩
lemma one_mem : (1:ℝ)∈I₁:=⟨zero_le_one,le_rfl⟩

lemma Bp.le {O:Set ℂ}{L M:ℝ}{γ:ℝ→ℂ}(h:Bp O L γ)(hLM:L≤M):Bp O M γ:=
  ⟨h.1,h.2.1,fun p hp f hf=>(h.2.2 p hp f hf).trans hLM⟩

lemma Bp.congr {O:Set ℂ}{L:ℝ}{γ η:ℝ→ℂ}(h:Bp O L γ)(he:EqOn γ η I₁):Bp O L η:=
  ⟨h.1.congr fun _ ht=>(he ht).symm,fun t ht=>(he ht) ▸ h.2.1 ht,
    fun p hp f hf=>h.2.2 p hp f ⟨hf.1,hf.2.1,fun t ht=>(hf.2.2 t ht).trans (he ht).symm⟩⟩

/-- Schwarz-Pick for the literal lifted path, not merely the
hyperbolic distance of its projected endpoints. -/
theorem bp_map {G:ℂ→ℂ}{O:Set ℂ}{g:ℝ→ℂ}{L:ℝ}
    (hG:DifferentiableOn ℂ G 𝔻)(hm:MapsTo G 𝔻 O)
    (hg:ContinuousOn g I₁)(hgm:MapsTo g I₁ 𝔻)(hL:dd (g 0) (g 1)≤L):
    Bp O L (G∘g):=by
  refine ⟨hG.continuousOn.comp hg hgm,hm.comp hgm,?_⟩
  intro p hp f hf
  obtain ⟨F,hF,hFm,hFe,hF0⟩:=hp.lift G hG hm (g 0) (hgm zero_mem)
    (f 0) (hf.2.1 zero_mem) (hf.2.2 0 zero_mem)
  have he:=lift_eq (q:=p) (convex_Icc (0:ℝ) 1).isPreconnected
    hf.1 (hF.continuousOn.comp hg hgm)
    (fun t ht=>hp.inj_near (mem_ball1.1 (hf.2.1 ht)))
    (fun t ht=>(hf.2.2 t ht).trans (hFe _ (hgm ht)).symm) zero_mem hF0.symm
  rw[he 0 zero_mem,he 1 one_mem]
  exact (dd_map hF hFm (mem_ball1.1 (hgm zero_mem)) (mem_ball1.1 (hgm one_mem))).trans hL

lemma cat_maps {O:Set ℂ}{γ η:ℝ→ℂ}(hγ:MapsTo γ I₁ O)(hη:MapsTo η I₁ O):
    MapsTo (cat γ η) I₁ O:=by
  intro t ht
  unfold cat
  split_ifs with h
  · exact hγ ⟨by linarith [ht.1],by linarith⟩
  · exact hη ⟨by linarith,by linarith [ht.2]⟩

lemma comp_cat (P:ℂ→ℂ)(γ η:ℝ→ℂ):P∘cat γ η=cat (P∘γ) (P∘η):=by
  funext t
  simp only [Function.comp_apply,cat]
  split_ifs <;>rfl

lemma Bp.cat {O:Set ℂ}{L M:ℝ}{γ η:ℝ→ℂ}(h:Bp O L γ)(h':Bp O M η)(he:γ 1=η 0):
    Bp O (L+M) (cat γ η):=by
  refine ⟨cat_cont h.1 h'.1 he,cat_maps h.2.1 h'.2.1,?_⟩
  intro p hp f hf
  let a:=fun t:ℝ=>f (t/2)
  let b:=fun t:ℝ=>f ((t+1)/2)
  have ham:MapsTo (fun t:ℝ=>t/2) I₁ I₁:=by intro t ht;constructor<;>linarith [ht.1,ht.2]
  have hbm:MapsTo (fun t:ℝ=>(t+1)/2) I₁ I₁:=by intro t ht;constructor<;>linarith [ht.1,ht.2]
  have ha:LiftPath p γ a:=by
    refine ⟨hf.1.comp (by fun_prop) ham,hf.2.1.comp ham,?_⟩
    intro t ht
    change p (f (t/2))=γ t
    rw[hf.2.2 _ (ham ht)]
    simp only [UnboundedNoWinding.cat,if_pos (by linarith [ht.2]:t/2≤1/2)]
    congr 1 <;>ring
  have hb:LiftPath p η b:=by
    refine ⟨hf.1.comp (by fun_prop) hbm,hf.2.1.comp hbm,?_⟩
    intro t ht
    change p (f ((t+1)/2))=η t
    rw[hf.2.2 _ (hbm ht)]
    rcases ht.1.eq_or_lt with h0|h0
    · rw[←h0];norm_num [UnboundedNoWinding.cat,he]
    · simp only [UnboundedNoWinding.cat,if_neg (by linarith :¬(t+1)/2≤1/2)]
      congr 1 <;>ring
  have H:=add_le_add (h.2.2 p hp a ha) (h'.2.2 p hp b hb)
  dsimp[a,b] at H
  norm_num at H
  exact (dd_tri (mem_ball1.1 (hf.2.1 zero_mem))
    (mem_ball1.1 (hf.2.1 ⟨by norm_num,by norm_num⟩)) (mem_ball1.1 (hf.2.1 one_mem))).trans H

lemma Br.le {Φ:ℂ→ℂ}{O:Set ℂ}{L M:ℝ}{a b:ℂ}(h:Br Φ O L a b)(hLM:L≤M):Br Φ O M a b:=by
  obtain ⟨g,hg,hb⟩:=h
  exact ⟨g,hg,hb.le hLM⟩

lemma Br.trans {Φ:ℂ→ℂ}{O:Set ℂ}{L M:ℝ}{a b c:ℂ}(h:Br Φ O L a b)(h':Br Φ O M b c):
    Br Φ O (L+M) a c:=by
  obtain ⟨g,hg,hb⟩:=h
  obtain ⟨g',hg',hb'⟩:=h'
  have e:g 1=g' 0:=hg.2.2.2.trans hg'.2.2.1.symm
  refine ⟨cat g g',⟨cat_cont hg.1 hg'.1 e,cat_maps hg.2.1 hg'.2.1,cat_zero.trans hg.2.2.1,
    cat_one.trans hg'.2.2.2⟩,?_⟩
  rw[comp_cat]
  exact hb.cat hb' (congrArg Φ e)

lemma segment_maps {a b:ℂ}{r:ℝ}(ha:a∈ball (0:ℂ) r)(hb:b∈ball (0:ℂ) r):
    MapsTo (fun t:ℝ=>a+(t:ℂ)*(b-a)) I₁ (ball (0:ℂ) r):=by
  intro t ht
  have H:=(convex_ball (0:ℂ) r) ha hb (sub_nonneg.2 ht.2) ht.1 (by ring:1-t+t=1)
  have he:a+(t:ℂ)*(b-a)=(1-t) • a+t • b:=by
    simp only [Complex.real_smul]
    push_cast
    ring
  change a+(t:ℂ)*(b-a)∈ball (0:ℂ) r
  rw[he];exact H

/-- Analytic disk contained in the true target piece. The connecting
segment is lifted through the particular original marking chart. -/
theorem bridge_of_disk {Φ A:ℂ→ℂ}{O:Set ℂ}{u v:ℂ}{L:ℝ}
    (hΦ:DifferentiableOn ℂ Φ 𝔻)(hA:DifferentiableOn ℂ A 𝔻)
    (hm:MapsTo A 𝔻 𝔻)(hO:MapsTo (Φ∘A) 𝔻 O)
    (hu:u∈𝔻)(hv:v∈𝔻)(hL:dd u v≤L):
    Br Φ O L (A u) (A v):=by
  let g:=fun t:ℝ=>u+(t:ℂ)*(v-u)
  have hgm:MapsTo g I₁ 𝔻:=segment_maps hu hv
  have hgc:ContinuousOn g I₁:=by dsimp[g];fun_prop
  refine ⟨A∘g,⟨hA.continuousOn.comp hgc hgm,hm.comp hgm,by simp[g],by simp[g]⟩,?_⟩
  have H:=bp_map (G:=Φ∘A) (hΦ.comp hA hm) hO hgc hgm (L:=L) (by simpa[g] using hL)
  exact H

end GeneralMultibrot.ActualB10BoundedPathClass
