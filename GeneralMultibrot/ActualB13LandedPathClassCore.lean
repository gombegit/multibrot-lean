/- Real fixed-end path classes with the terminal landing point
allowed to belong to the removed finite postcritical set. Every
other point of the ENTIRE homotopy stays in the prescribed
physical complement. This is the proper-end variant of the
existing B10 SameClass; the bridge is separate. -/
module
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2500000

local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

def LandedPath (O:Set ℂ)(a b:ℂ)(γ:ℝ→ℂ):Prop:=
  ContinuousOn γ I₁∧MapsTo γ I₀ O∧γ 0=a∧γ 1=b

def Lnd (O:Set ℂ)(g h:ℝ→ℂ):Prop:=
  ∃H:ℝ×ℝ→ℂ,ContinuousOn H (I₁×ˢI₁)∧MapsTo H (I₁×ˢI₀) O∧
    (∀t∈I₁,H (0,t)=g t∧H (1,t)=h t)∧
    ∀s∈I₁,H (s,0)=g 0∧H (s,1)=g 1

def join (g h:ℝ→ℂ)(t:ℝ):ℂ:=if t≤1/2 then g (2*t) else h (2*t-1)

def reversePath (g:ℝ→ℂ)(t:ℝ):ℂ:=g (1-t)

lemma zI:(0:ℝ)∈I₁:=⟨le_rfl,zero_le_one⟩
lemma oI:(1:ℝ)∈I₁:=⟨zero_le_one,le_rfl⟩
lemma zI₀:(0:ℝ)∈I₀:=⟨le_rfl,zero_lt_one⟩
lemma landed_sub:I₀⊆I₁:=Ico_subset_Icc_self

lemma join_zero (g h:ℝ→ℂ):join g h 0=g 0:=by norm_num[join]
lemma join_one (g h:ℝ→ℂ):join g h 1=h 1:=by norm_num[join]

lemma Lnd.ends {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h):g 0=h 0∧g 1=h 1:=by
  obtain ⟨H,_,_,hE,hF⟩:=S
  exact ⟨((hF 1 oI).1).symm.trans (hE 0 zI).2,
    ((hF 1 oI).2).symm.trans (hE 1 oI).2⟩

lemma Lnd.left_path {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h):LandedPath O (g 0) (g 1) g:=by
  obtain ⟨H,hC,hM,hE,hF⟩:=S
  refine ⟨(hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨zI,ht⟩)).congr (fun t ht=>(hE _ ht).1.symm),?_,rfl,rfl⟩
  intro t ht
  rw[←(hE _ (landed_sub ht)).1]
  exact hM ⟨zI,ht⟩

lemma Lnd.right_path {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h):LandedPath O (g 0) (g 1) h:=by
  have hEnds:=S.ends
  obtain ⟨H,hC,hM,hE,hF⟩:=S
  refine ⟨(hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨oI,ht⟩)).congr (fun t ht=>(hE _ ht).2.symm),?_,hEnds.1.symm,hEnds.2.symm⟩
  intro t ht
  rw[←(hE _ (landed_sub ht)).2]
  exact hM ⟨oI,ht⟩

lemma Lnd.refl {O:Set ℂ}{g:ℝ→ℂ}(hc:ContinuousOn g I₁)(hm:MapsTo g I₀ O):
    Lnd O g g:=
  ⟨fun z=>g z.2,hc.comp continuous_snd.continuousOn (fun _ hz=>hz.2),
    hm.comp (fun _ hz=>hz.2),by simp,by simp⟩

lemma Lnd.symm {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h):Lnd O h g:=by
  have hEnds:=S.ends
  obtain ⟨H,hC,hM,hE,hF⟩:=S
  let E:=fun z:ℝ×ℝ=>(1-z.1,z.2)
  have hEc:Continuous E:=by dsimp[E];fun_prop
  have hEm:MapsTo E (I₁×ˢI₁) (I₁×ˢI₁):=by
    intro z hz
    exact ⟨⟨by linarith[hz.1.2],by linarith[hz.1.1]⟩,hz.2⟩
  have hEm₀:MapsTo E (I₁×ˢI₀) (I₁×ˢI₀):=by
    intro z hz
    exact ⟨⟨by linarith[hz.1.2],by linarith[hz.1.1]⟩,hz.2⟩
  refine ⟨H∘E,hC.comp hEc.continuousOn hEm,hM.comp hEm₀,?_,?_⟩
  · intro t ht
    simpa[E] using And.intro (hE t ht).2 (hE t ht).1
  · intro s hs
    have Hs:=hF (1-s) ⟨by linarith[hs.2],by linarith[hs.1]⟩
    simpa[E,hEnds.1,hEnds.2] using Hs

lemma Lnd.trans {O:Set ℂ}{g h k:ℝ→ℂ}(S:Lnd O g h)(T:Lnd O h k):Lnd O g k:=by
  have hEnds:=S.ends
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=S
  obtain ⟨H,Hc,Hm,He,Hf⟩:=T
  let L:=Icc (0:ℝ) (1/2)×ˢI₁
  let R:=Icc (1/2:ℝ) 1×ˢI₁
  let A:=fun z:ℝ×ℝ=>(2*z.1,z.2)
  let B:=fun z:ℝ×ℝ=>(2*z.1-1,z.2)
  let F:=fun z:ℝ×ℝ=>if z.1≤1/2 then G (A z) else H (B z)
  have hAc:Continuous A:=by dsimp[A];fun_prop
  have hBc:Continuous B:=by dsimp[B];fun_prop
  have hAm:MapsTo A L (I₁×ˢI₁):=by
    intro z hz
    exact ⟨⟨by linarith[hz.1.1],by linarith[hz.1.2]⟩,hz.2⟩
  have hBm:MapsTo B R (I₁×ˢI₁):=by
    intro z hz
    exact ⟨⟨by linarith[hz.1.1],by linarith[hz.1.2]⟩,hz.2⟩
  have hEq:I₁×ˢI₁=L∪R:=by
    dsimp[L,R]
    rw[←union_prod,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hFc:ContinuousOn F (I₁×ˢI₁):=by
    rw[hEq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · exact (Gc.comp hAc.continuousOn hAm).congr (fun z hz=>if_pos hz.1.2)
    · refine (Hc.comp hBc.continuousOn hBm).congr (fun z hz=>?_ )
      rcases hz.1.1.eq_or_lt with h|h
      · have e:z.1=1/2:=h.symm
        dsimp[F,A,B]
        rw[e,if_pos le_rfl]
        norm_num
        exact (Ge _ hz.2).2.trans (He _ hz.2).1.symm
      · exact if_neg (not_le.2 h)
  refine ⟨F,hFc,?_,?_,?_⟩
  · intro z hz
    dsimp[F]
    split_ifs with h
    · exact Gm ⟨⟨by dsimp[A];linarith[hz.1.1],by dsimp[A];linarith⟩,hz.2⟩
    · exact Hm ⟨⟨by dsimp[B];linarith,by dsimp[B];linarith[hz.1.2]⟩,hz.2⟩
  · intro t ht
    constructor
    · simpa[F,A] using (Ge _ ht).1
    · have hn : ¬ (1:ℝ) ≤ 1/2 := by norm_num
      simp only [F,Prod.fst,if_neg hn,B,Prod.snd]
      norm_num
      exact (He _ ht).2
  · intro s hs
    by_cases h:s≤1/2
    · simp only [F,Prod.fst,if_pos h,A,Prod.snd]
      exact Gf (2*s) ⟨by linarith[hs.1],by linarith⟩
    · simp only [F,Prod.fst,if_neg h,B,Prod.snd,hEnds.1,hEnds.2]
      exact Hf (2*s-1) ⟨by linarith,by linarith[hs.2]⟩

lemma Lnd.comp {O O':Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)
    {F:ℂ→ℂ}(hFc:Continuous F)(hFm:MapsTo F O O'):
    Lnd O' (F∘g) (F∘h):=by
  obtain ⟨H,hC,hM,hE,hEnd⟩:=S
  exact ⟨F∘H,hFc.continuousOn.comp hC (mapsTo_univ _ _),hFm.comp hM,
    fun t ht=>⟨congrArg F (hE _ ht).1,congrArg F (hE _ ht).2⟩,
    fun s hs=>⟨congrArg F (hEnd _ hs).1,congrArg F (hEnd _ hs).2⟩⟩

lemma Lnd.mono {O O':Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)(hO:O⊆O'):
    Lnd O' g h:=by
  obtain ⟨H,hC,hM,hE,hEnd⟩:=S
  exact ⟨H,hC,hM.mono_right hO,hE,hEnd⟩

end GeneralMultibrot.ActualB13LandedPathClass
