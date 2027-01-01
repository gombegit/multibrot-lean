/- Trivial actual source gap deletion with fixed physical endpoints.
A proper homotopy avoiding the actual compact core has one end collar
at both tails; using uniform proper-tail avoidance, insert a continuous
time cutoff equal to zero at each completed endpoint. This extends the
proper homotopy into a literal relative-endpoint homotopy in the
original (larger) physical surface. No collapsing of a whole arc or
unproved finite concatenation surgery is assumed. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveTrivialGapCompression
set_option maxHeartbeats 4000000
local notation "I"=>unitInterval

/-- A truly trivial proper path can never run between two different
marked ends. A compact-core avoiding replacement stays in the one
actual disjoint end collar, and uniform proper homotopy preserves both
end labels and the low tails. -/
theorem actual_trivial_contraction {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(β:J→Y)(e f:ι)
    (hStart:∃r>0,∀t:J,(t:ℝ)<r→ β t∈O H L e)
    (hFinish:∃r>0,∀t:J,1-r<(t:ℝ)→ β t∈O H L f)
    (hT:PTriv β):
    e=f∧∃G:I×J→Y,IsProperMap G∧(∀t,G (0,t)=β t)∧(∀t,G (1,t)∈O H L e)∧
      (∃r>0,∀s:I,∀t:J,(t:ℝ)<r→ G (s,t)∈O H L e)∧
      (∃r>0,∀s:I,∀t:J,1-r<(t:ℝ)→ G (s,t)∈O H L e):=by
  obtain ⟨δ,⟨G,hG,hG0,hG1⟩,hAvoid⟩:=hT (K H L) (Kcompact H L)
  have hCov:(K H L)ᶜ⊆⋃i,O H L i:=by rw [K,compl_compl]
  obtain ⟨r,hr,hR⟩:=proper_uniform_low (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) hCov hG e
    (by obtain ⟨r,hr,hR⟩:=hStart;exact ⟨r,hr,fun t ht=>by rw [hG0];exact hR t ht⟩)
  obtain ⟨s,hs,hS⟩:=proper_uniform_high (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) hCov hG f
    (by obtain ⟨s,hs,hS⟩:=hFinish;exact ⟨s,hs,fun t ht=>by rw [hG0];exact hS t ht⟩)
  have hδc:Continuous δ:=(hG.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun t=>hG1 t)
  letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hRange:IsPreconnected (range δ):=isPreconnected_range hδc
  let W:Set Y:=⋃i:{i:ι//i≠e},O H L i.val
  have hWo:IsOpen W:=isOpen_iUnion fun i=>Oopen H L i.val
  have hDis:Disjoint (O H L e) W:=by
    apply disjoint_left.2
    intro x hx hW
    obtain ⟨i,hi⟩:=mem_iUnion.1 hW
    exact disjoint_left.1 (Odisj H L i.2.symm) hx hi
  have hSub:range δ⊆O H L e∪W:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hCov (hAvoid t))
    by_cases he:i=e
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i,he⟩,hi⟩)
  obtain ⟨t0,ht0,_⟩:=choose_low_time hr one_pos
  have hD0:δ t0∈O H L e:=hG1 t0 ▸ hR 1 t0 ht0
  have hAll:=hRange.subset_left_of_subset_union (Oopen H L e) hWo hDis hSub ⟨δ t0,mem_range_self _,hD0⟩
  obtain ⟨t1,ht1,_⟩:=choose_high_time hs one_pos
  have hD1:δ t1∈O H L f:=hG1 t1 ▸ hS 1 t1 ht1
  have he:e=f:=by
    by_contra hn;exact disjoint_left.1 (Odisj H L hn) (hAll (mem_range_self t1)) hD1
  refine ⟨he,G,hG,hG0,fun t=>hG1 t ▸ hAll (mem_range_self t),⟨r,hr,hR⟩,⟨s,hs,?_⟩⟩
  intro u t ht
  exact he.symm ▸ hS u t ht

/-- A complete physical gap whose interior admits a true proper
contraction with uniformly controlled endpoint tails admits a genuine
continuous relative-endpoint homotopy in a larger physical surface.
The final full path lies in the designated larger neighborhood. -/
theorem actual_complete_gap_cutoff_homotopy {Y X U:Set ℂ}
    (hYX:Y⊆X)(γ:C(I,ℂ))(hγ:∀t:I,t≠0→t≠1→ γ t∈Y)
    (hEX:γ 0∈X∧γ 1∈X)(hEU:γ 0∈U∧γ 1∈U)
    (G:I×J→Y)(hG:Continuous G)(hG0:∀t,G (0,t)=gapPath γ hγ t)
    (hG1:∀t,(G (1,t):ℂ)∈U)
    (r s:ℝ)(hr:0<r)(hs:0<s)
    (hLow:∀u:I,∀t:J,(t:ℝ)<r→(G (u,t):ℂ)∈U)
    (hHigh:∀u:I,∀t:J,1-s<(t:ℝ)→(G (u,t):ℂ)∈U):
    ∃B:C(I×I,ℂ),(∀u t,B (u,t)∈X)∧(∀t,B (0,t)=γ t)∧
      (∀u,B (u,0)=γ 0∧B (u,1)=γ 1)∧∀t,B (1,t)∈U:=by
  let b:=min (min r s) (1/4)/4
  have hb:0<b:=div_pos (lt_min (lt_min hr hs) (by norm_num)) (by norm_num)
  have hbr:2*b<r:=by dsimp [b];linarith [min_le_left (min r s) (1/4:ℝ),min_le_left r s]
  have hbs:2*b<s:=by dsimp [b];linarith [min_le_left (min r s) (1/4:ℝ),min_le_right r s]
  have hb1:2*b<1/2:=by dsimp [b];linarith [min_le_right (min r s) (1/4:ℝ)]
  let f:ℝ→ℝ:=fun t=>min 1 (min (max 0 ((t-b)/b)) (max 0 (((1-t)-b)/b)))
  have hf:Continuous f:=by unfold f;fun_prop
  have hfm(t:ℝ):f t∈Icc (0:ℝ) 1:=⟨le_min zero_le_one (le_min (le_max_left _ _) (le_max_left _ _)),min_le_left _ _⟩
  have hf0{t:ℝ}(ht:t≤b):f t=0:=by
    unfold f
    have hA:0≤max 0 (((1-t)-b)/b):=le_max_left _ _
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hb.le),min_eq_left hA,min_eq_right zero_le_one]
  have hf1{t:ℝ}(ht:1-b≤t):f t=0:=by
    unfold f
    have h0:1-t-b≤0:=by linarith
    have hA:0≤max 0 ((t-b)/b):=le_max_left _ _
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h0 hb.le),min_eq_right hA,min_eq_right zero_le_one]
  have hfMid{t:ℝ}(ht:2*b≤t)(ht':t≤1-2*b):f t=1:=by
    unfold f
    have hL:1≤(t-b)/b:=(le_div_iff₀ hb).2 (by linarith)
    have hR:1≤((1-t)-b)/b:=(le_div_iff₀ hb).2 (by linarith)
    exact min_eq_left (le_min (hL.trans (le_max_right _ _)) (hR.trans (le_max_right _ _)))
  let time:I×I→I:=fun q=>⟨(q.1:ℝ)*f q.2,mul_nonneg q.1.2.1 (hfm _).1,
    (mul_le_mul_of_nonneg_left (hfm _).2 q.1.2.1).trans (by simpa using q.1.2.2)⟩
  have htime:Continuous time:=((continuous_subtype_val.comp continuous_fst).mul (hf.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let B:I×I→ℂ:=fun q=>if ht:(q.2:ℝ)∈Ioo 0 1 then (G (time q,⟨q.2,ht⟩):ℂ) else γ q.2
  have hAgree(q:I×I)(ht:f q.2=0):B q=γ q.2:=by
    by_cases hu:(q.2:ℝ)∈Ioo 0 1
    · have ht0:time q=0:=Subtype.ext (by simp [time,ht])
      simp only [B,hu,dite_true,ht0,hG0,gapPath,toClosed]
    · dsimp only [B];rw [dif_neg hu]
  have hBc:Continuous B:=by
    let J₀:Set (I×I):={q|(q.2:ℝ)∈Ioo 0 1}
    have hJo:IsOpen J₀:=isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    have hBJ:ContinuousOn B J₀:=by
      apply continuousOn_iff_continuous_domRestrict.2
      let m:J₀→I×J:=fun q=>(time q.1,⟨q.1.2,q.2⟩)
      have hm:Continuous m:=(htime.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have h:=continuous_subtype_val.comp (hG.comp hm)
      exact h.congr (fun q=>by
        have hq:(q.1.2:ℝ)∈Ioo 0 1:=q.2
        change (G (m q):ℂ)=B q.1
        dsimp only [B]
        rw [dif_pos hq])
    apply continuous_iff_continuousAt.2
    intro q
    by_cases hq:q∈J₀
    · exact hBJ.continuousAt (hJo.mem_nhds hq)
    · have hEnd:(q.2:ℝ)=0∨(q.2:ℝ)=1:=by
        by_contra! hn
        exact hq ⟨lt_of_le_of_ne q.2.2.1 hn.1.symm,lt_of_le_of_ne q.2.2.2 hn.2⟩
      have hc:ContinuousAt (γ∘Prod.snd) q:=(γ.continuous.comp continuous_snd).continuousAt
      rcases hEnd with h0|h1
      · have hev:∀ᶠ w:I×I in 𝓝 q,(w.2:ℝ)<b:=(continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.eventually
          (gt_mem_nhds (by change (q.2:ℝ)<b;rw [h0];exact hb))
        exact hc.congr (hev.mono (fun w hw=>(hAgree w (hf0 hw.le)).symm))
      · have hev:∀ᶠ w:I×I in 𝓝 q,1-b<(w.2:ℝ):=(continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.eventually
          (lt_mem_nhds (by change 1-b<(q.2:ℝ);rw [h1];linarith))
        exact hc.congr (hev.mono (fun w hw=>(hAgree w (hf1 hw.le)).symm))
  refine ⟨⟨B,hBc⟩,?_,?_,?_,?_⟩
  · intro u t
    change B (u,t)∈X
    by_cases ht:(t:ℝ)∈Ioo 0 1
    · rw [show B (u,t)=(G (time (u,t),⟨t,ht⟩):ℂ) by dsimp only [B];rw [dif_pos ht]]
      exact hYX (G _).2
    · have hEnd:t=0∨t=1:=by
        rcases eq_or_lt_of_le t.2.1 with he|he
        · exact Or.inl (Subtype.ext he.symm)
        rcases eq_or_lt_of_le t.2.2 with he'|he'
        · exact Or.inr (Subtype.ext he')
        exact False.elim (ht ⟨he,he'⟩)
      rw [show B (u,t)=γ t by dsimp only [B];rw [dif_neg ht]]
      rcases hEnd with rfl|rfl
      · exact hEX.1
      · exact hEX.2
  · intro t
    by_cases ht:(t:ℝ)∈Ioo 0 1
    · have htime0:time (0,t)=0:=Subtype.ext (by simp [time])
      change B (0,t)=γ t
      dsimp only [B];rw [dif_pos ht,htime0,hG0];rfl
    · change B (0,t)=γ t;dsimp only [B];rw [dif_neg ht]
  · intro u
    exact ⟨hAgree (u,0) (hf0 hb.le),hAgree (u,1) (hf1 (show 1-b≤(1:ℝ) from sub_le_self _ hb.le))⟩
  · intro t
    by_cases ht:(t:ℝ)∈Ioo 0 1
    · change B (1,t)∈U
      dsimp only [B];rw [dif_pos ht]
      by_cases hlo:(t:ℝ)<2*b
      · exact hLow _ _ (hlo.trans hbr)
      by_cases hhi:1-2*b<(t:ℝ)
      · exact hHigh _ _ (by linarith)
      have htm:time (1,t)=1:=Subtype.ext (by simp [time,hfMid (not_lt.1 hlo) (not_lt.1 hhi)])
      rw [htm];exact hG1 _
    · change B (1,t)∈U
      dsimp only [B];rw [dif_neg ht]
      rcases eq_or_lt_of_le t.2.1 with he|he
      · rw [show t=0 from Subtype.ext he.symm];exact hEU.1
      rcases eq_or_lt_of_le t.2.2 with he'|he'
      · rw [show t=1 from Subtype.ext he'];exact hEU.2
      exact False.elim (ht ⟨he,he'⟩)

end GeneralMultibrot.ActualPrimitiveTrivialGapCompression
