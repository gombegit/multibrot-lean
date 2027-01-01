/- Exact proper-end class calculus, retaining the landing point
while removing EVERY earlier point of the square from the
specified puncture set. No assumption about f preserving the
whole positive-orbit complement is made. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem Lnd.congr {O:Set ℂ}{g h g' h':ℝ→ℂ}(S:Lnd O g h)
    (hg:EqOn g g' I₁)(hh:EqOn h h' I₁):Lnd O g' h':=by
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=S
  exact ⟨G,Gc,Gm,fun t ht=>⟨(Ge _ ht).1.trans (hg ht),(Ge _ ht).2.trans (hh ht)⟩,
    fun s hs=>⟨(Gf _ hs).1.trans (hg zI),(Gf _ hs).2.trans (hg oI)⟩⟩

theorem Lnd.full_square {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)(hEnd:g 1∈O):
    ∃H:ℝ×ℝ→ℂ,ContinuousOn H (I₁×ˢI₁)∧MapsTo H (I₁×ˢI₁) O∧
      (∀t∈I₁,H (0,t)=g t∧H (1,t)=h t)∧∀s∈I₁,H (s,0)=g 0∧H (s,1)=g 1:=by
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=S
  refine ⟨G,Gc,?_,Ge,Gf⟩
  intro z hz
  by_cases e:z.2=1
  · have h:G z=g 1:=by have h:=(Gf _ hz.1).2;rcases z with ⟨s,t⟩;dsimp at e;subst t;exact h
    rwa[h]
  · exact Gm ⟨hz.1,hz.2.1,lt_of_le_of_ne hz.2.2 e⟩

theorem Lnd.cat {O:Set ℂ}{g g' h h':ℝ→ℂ}
    (S:Lnd O g g')(T:Lnd O h h')(he:g 1=h 0):
    Lnd O (join g h) (join g' h'):=by
  have hEnd:g 1∈O:=he ▸ T.left_path.2.1 zI₀
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=S.full_square hEnd
  obtain ⟨H,Hc,Hm,He,Hf⟩:=T
  let F:=fun z:ℝ×ℝ=>if z.2≤1/2 then G (z.1,2*z.2) else H (z.1,2*z.2-1)
  have hL:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2)) (I₁×ˢIcc 0 (1/2)) (I₁×ˢI₁):=by
    intro z hz;exact ⟨hz.1,⟨by linarith[hz.2.1],by linarith[hz.2.2]⟩⟩
  have hR:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2-1)) (I₁×ˢIcc (1/2) 1) (I₁×ˢI₁):=by
    intro z hz;exact ⟨hz.1,⟨by linarith[hz.2.1],by linarith[hz.2.2]⟩⟩
  have hUnion:I₁×ˢI₁=(I₁×ˢIcc 0 (1/2))∪(I₁×ˢIcc (1/2) 1):=by
    rw[←prod_union,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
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
    · exact Gm ⟨hz.1,⟨by linarith[hz.2.1],by linarith⟩⟩
    · exact Hm ⟨hz.1,⟨by linarith,by linarith[hz.2.2]⟩⟩
  · intro t ht
    by_cases h0:t≤1/2
    · simp only[F,join,h0,ite_true]
      exact Ge _ ⟨by linarith[ht.1],by linarith⟩
    · simp only[F,join,h0,ite_false]
      exact He _ ⟨by linarith,by linarith[ht.2]⟩
  · intro s hs
    constructor
    · simpa[F,join] using (Gf s hs).1
    · norm_num[F,join]
      exact (Hf s hs).2

theorem Lnd.reverse {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)(hEnd:g 1∈O):
    Lnd O (reversePath g) (reversePath h):=by
  obtain ⟨G,Gc,Gm,Ge,Gf⟩:=S.full_square hEnd
  let A:=fun z:ℝ×ℝ=>(z.1,1-z.2)
  have hAc:Continuous A:=by dsimp[A];fun_prop
  have hAm:MapsTo A (I₁×ˢI₁) (I₁×ˢI₁):=by
    intro z hz
    exact ⟨hz.1,⟨by linarith[hz.2.2],by linarith[hz.2.1]⟩⟩
  refine ⟨G∘A,Gc.comp hAc.continuousOn hAm,(Gm.comp hAm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    exact Ge (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩
  · intro s hs
    simpa[A,reversePath] using And.intro (Gf s hs).2 (Gf s hs).1

/-- Reparametrizations of a proper landed path never touch its
terminal point earlier. This condition is essential. -/
theorem Lnd.reparam {O:Set ℂ}{g:ℝ→ℂ}(hc:ContinuousOn g I₁)(hm:MapsTo g I₀ O)
    {a b:ℝ→ℝ}(ha:ContinuousOn a I₁)(hb:ContinuousOn b I₁)
    (haM:MapsTo a I₁ I₁)(hbM:MapsTo b I₁ I₁)
    (haM₀:MapsTo a I₀ I₀)(hbM₀:MapsTo b I₀ I₀)
    (h0:a 0=b 0)(h1:a 1=b 1):
    Lnd O (g∘a) (g∘b):=by
  let F:=fun z:ℝ×ℝ=>(1-z.1)*a z.2+z.1*b z.2
  have hA:ContinuousOn (fun z:ℝ×ℝ=>a z.2) (I₁×ˢI₁):=ha.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have hB:ContinuousOn (fun z:ℝ×ℝ=>b z.2) (I₁×ˢI₁):=hb.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have hF:ContinuousOn F (I₁×ˢI₁):=
    ((continuous_const.sub continuous_fst).continuousOn.mul hA).add
     (continuous_fst.continuousOn.mul hB)
  have hM:MapsTo F (I₁×ˢI₁) I₁:=by
    intro z hz
    have A:=haM hz.2
    have B:=hbM hz.2
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hz.1.2) A.1) (mul_nonneg hz.1.1 B.1),?_⟩
    have hL:=mul_le_mul_of_nonneg_left A.2 (sub_nonneg.2 hz.1.2)
    have hR:=mul_le_mul_of_nonneg_left B.2 hz.1.1
    dsimp[F]
    linarith
  have hM₀:MapsTo F (I₁×ˢI₀) I₀:=by
    intro z hz
    refine ⟨(hM ⟨hz.1,landed_sub hz.2⟩).1,?_⟩
    have A:=haM₀ hz.2
    have B:=hbM₀ hz.2
    by_cases h:z.1=0
    · simpa[F,h] using A.2
    · have hL:=mul_le_mul_of_nonneg_left A.2.le (sub_nonneg.2 hz.1.2)
      have hR:=mul_lt_mul_of_pos_left B.2 (lt_of_le_of_ne hz.1.1 (Ne.symm h))
      dsimp[F]
      linarith
  refine ⟨g∘F,hc.comp hF hM,hm.comp hM₀,?_,?_⟩
  · simp[F]
  · intro s hs
    have hE(t:ℝ)(ht:a t=b t):(1-s)*a t+s*b t=a t:=by rw[←ht];ring
    simp only[Function.comp_apply,F,hE 0 h0,hE 1 h1,and_self]

theorem Lnd.compOn {O O' V:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)
    {F:ℂ→ℂ}(hFc:ContinuousOn F V)(hOV:O⊆V)(hg:g 1∈V)
    (hFm:MapsTo F O O'):
    Lnd O' (F∘g) (F∘h):=by
  obtain ⟨H,hC,hM,hE,hEnd⟩:=S
  have hHV:MapsTo H (I₁×ˢI₁) V:=by
    intro z hz
    by_cases e:z.2=1
    · have h:H z=g 1:=by have h:=(hEnd _ hz.1).2;rcases z with ⟨s,t⟩;dsimp at e;subst t;exact h
      rwa[h]
    · exact hOV (hM ⟨hz.1,hz.2.1,lt_of_le_of_ne hz.2.2 e⟩)
  exact ⟨F∘H,hFc.comp hC hHV,hFm.comp hM,
    fun t ht=>⟨congrArg F (hE _ ht).1,congrArg F (hE _ ht).2⟩,
    fun s hs=>⟨congrArg F (hEnd _ hs).1,congrArg F (hEnd _ hs).2⟩⟩

end GeneralMultibrot.ActualB13LandedPathClass
