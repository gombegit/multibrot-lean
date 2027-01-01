/-
Unlike the round-star connector, this matched reference stays on
its actual target host half-annulus until the fixed beta point.
The source is the actual positive inverse branch along the same
whole path, so it stays in the true fine inverse host and avoids
the inflated compact bush until its genuine boundary marker.
-/
module
public import GeneralMultibrot.ActualDLH4JordanFixedGateConnector
public import GeneralMultibrot.ActualDLReferenceInsideSimpleStart
@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ActualRayStripPullback
noncomputable section
open GeneralMultibrot.ActualDynamicalSectorSeparation (completedRay completedRay_green extendLanding)
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_matched_jordan_host_reference_simple {d:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)
    (Rs Rt:RaySector hd a){J U Ω D E W K:Set ℂ}(H:ℂ≃ₜℂ)
    (hHJ:H '' J=filledJuliaSet d a)(hU:IsOpen U)(hΩ:TauCeti.IsJordanDomain Ω)
    (hD:IsOpen D)(hE:IsOpen E)(hW:IsOpen W)(hK:IsCompact K)(hKJ:K⊆J)
    (hDW:D⊆W)(hEW:E⊆W)
    {F g:ℂ→ℂ}(s:ℕ)(hF:Continuous F)(hCon:∀z∈U,H (F z)=(criticalIter d a)^[s] (H z))
    (hg:ContinuousOn g E)(hgD:MapsTo g E D)(hgF:∀z∈E,F (g z)=z)(hFinj:InjOn F D)
    {A B A' B':ℝ}{j:ℤ}(hA':A'=(d:ℝ)^s*A+j)(hB':B'=(d:ℝ)^s*B+j)
    (hAs:A∈Icc Rs.A Rs.B)(hBs:B∈Ioo Rs.A Rs.B)(hAt:A'∈Icc Rt.A Rt.B)(hBt:B'∈Ioo Rt.A Rt.B)
    {p q p':ℂ}(hp:(criticalIter d a)^[s] p=p')(hq:(criticalIter d a)^[s] q=q)
    (hqS:q∈Rs.reg)(hqT:q∈Rt.reg)
    (hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 q))
    (hqD:H.symm q∈D)(hqE:H.symm q∈E)(hp'ne:p'≠q)
    (hqFr:H.symm q∈frontier Ω)(hqOutside:H.symm q∉K)(hp'Ω:H.symm p'∈Ω)
    (hMs:IsCompact (H.symm ''(closure Rs.reg∩filledJuliaSet d a)))
    (hMsU:H.symm ''(closure Rs.reg∩filledJuliaSet d a)⊆U∩W)
    (hMtW:H.symm ''(closure Rt.reg∩filledJuliaSet d a)⊆W)
    (hMsΩ:(H.symm ''(closure Rs.reg∩filledJuliaSet d a))\{H.symm q}⊆Ω)
    (hMtΩ:(H.symm ''(closure Rt.reg∩filledJuliaSet d a))\{H.symm q}⊆Ω)
    (hOnly:∀z∈H.symm ''(closure Rs.reg∩filledJuliaSet d a),F z=H.symm q→z=H.symm q)
    (hSameBase:Rs.reg⊆Rt.reg)
    (hDbase:D⊆H.symm '' Rt.reg)(hEbase:E⊆H.symm '' Rt.reg):
    ∃Γ:Path (H.symm p) (H.symm q),∃Λ:Path (H.symm p') (H.symm q),
      (∀t:I,F (Γ t)=Λ t)∧(∀t∈Ioo (0:I) 1,Λ t∈Ω\K)∧
      (∀t:I,0<t→Γ t∈W∧Λ t∈W)∧
      (∀t:I,0<t→Γ t∈H.symm ''Rt.reg∧Λ t∈H.symm ''Rt.reg)∧
      InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
  let M:=H.symm ''(closure Rs.reg∩filledJuliaSet d a)
  let Q:=H.symm ''(closure Rt.reg∩filledJuliaSet d a)
  let α:=H.symm q
  have hαM:α∈M:=by
    have hqK:q∈filledJuliaSet d a:=by
      have hG:=completedRay_green hd ha hB 0 le_rfl
      rw [completedRay,extendLanding,if_neg (not_lt_of_ge le_rfl)] at hG
      by_contra hn;exact (greenPotential_pos_of_not_mem_filled hd hn).ne' hG
    exact mem_image_of_mem _ ⟨subset_closure hqS,hqK⟩
  have hFα:F α=α:=H.injective (by rw [hCon _ (hMsU hαM).1,show H α=q from H.apply_symm_apply _,hq])
  let Bad:=F ''(M\D)
  have hBad:IsCompact Bad:=(hMs.diff hD).image hF
  have hαBad:α∉Bad:=by
    rintro ⟨z,hz,hzF⟩
    exact hz.2 ((hOnly z hz.1 hzF).symm ▸ hqD)
  let E' := (E∩Badᶜ∩Kᶜ) \ {H.symm p'}
  have hE'o:IsOpen E':=((hE.inter hBad.isClosed.isOpen_compl).inter hK.isClosed.isOpen_compl).sdiff isClosed_singleton
  have hαE':α∈E':=⟨⟨⟨hqE,hαBad⟩,hqOutside⟩,fun h=>hp'ne (H.symm.injective h.symm)⟩
  obtain ⟨O,hO,hαO,hClO,hConnect⟩:=actual_H4_jordan_fixed_gate_neighborhood hΩ hE'o hqFr hαE'
  have hClE:closure O⊆E:=fun z hz=>(hClO hz).1.1.1
  have hStart: H.symm p'∉closure O:=fun h=>(hClO h).2 rfl
  let Ws:=(Ω∪F⁻¹'O)∩(D∪F⁻¹'(closure O)ᶜ)
  let Wt:=Ω∪O
  have hWs:IsOpen Ws:=(hΩ.isOpen.union (hO.preimage hF)).inter
    (hD.union (isClosed_closure.isOpen_compl.preimage hF))
  have hWt:IsOpen Wt:=hΩ.isOpen.union hO
  have hMW:M⊆Ws:=by
    intro z hz
    constructor
    · by_cases h:z=α
      · subst z;exact Or.inr (by change F α∈O;rw [hFα];exact hαO)
      · exact Or.inl (hMsΩ ⟨hz,h⟩)
    · by_cases h:z∈D
      · exact Or.inl h
      · exact Or.inr fun he=>(hClO he).1.1.2 ⟨z,⟨hz,h⟩,rfl⟩
  have hQW:Q⊆Wt:=by
    intro z hz
    by_cases h:z=α
    · exact Or.inr (h.symm ▸ hαO)
    · exact Or.inl (hMtΩ ⟨hz,h⟩)
  let Ws':=Ws∩W
  let Wt':=Wt∩W
  obtain ⟨Γ₀,Λ₀,hPath,hInside,hOut,hΓi,hΛi⟩:=actual_localized_inside_reference_simple_start ha Rs Rt H hHJ hU
    (hWs.inter hW) (hWt.inter hW) (show M⊆U∩Ws' from fun z hz=>⟨(hMsU hz).1,hMW hz,(hMsU hz).2⟩)
    (show Q⊆Wt' from fun z hz=>⟨hQW hz,hMtW hz⟩) s hCon hA' hB' hAs hBs hAt hBt hp hq hqS hqT hA hB
  have hWs0:∀z∈Ws,F z∉O→z∈Ω:=fun z hz he=>hz.1.resolve_right he
  have hWt0:∀z∈Wt,z∉O→z∈Ω:=fun z hz he=>hz.resolve_right he
  have hD0:∀z∈Ws,F z∈closure O→z∈D:=fun z hz he=>hz.2.resolve_right (not_not.mpr he)
  obtain ⟨t,ht0,ht1,htΩ,htD,htE,hPrefix⟩:=actual_H4_first_hit_closed_gate hO hαO hStart hClE
    hWs0 hWt0 hD0 Γ₀ Λ₀ (fun t=>⟨(hPath t).1.2.1,(hPath t).2.1.1,(hPath t).2.2⟩)
  obtain ⟨lp,hlpCl,hlpΩ⟩:=hConnect (Λ₀ t) ⟨htΩ.2,htΩ.1⟩
  have hLpE:∀u:I,lp u∈E:=fun u=>hClE (hlpCl u)
  have hg0:g (Λ₀ t)=Γ₀ t:=hFinj (hgD htE) htD ((hgF _ htE).trans ((hPath t).2.2).symm)
  have hg1:g α=α:=hFinj (hgD hqE) hqD ((hgF _ hqE).trans hFα.symm)
  let γ:Path (Γ₀ t) α:=
    ⟨⟨g∘lp,hg.comp_continuous lp.continuous hLpE⟩,by change g (lp 0) = _; rw [lp.source,hg0],by change g (lp 1) = _; rw [lp.target,hg1]⟩
  let Γa:Path (H.symm p) (Γ₀ t):=(Γ₀.subpath 0 t).cast Γ₀.source.symm rfl
  let Λa:Path (H.symm p') (Λ₀ t):=(Λ₀.subpath 0 t).cast Λ₀.source.symm rfl
  let Γ:=Γa.trans γ
  let Λ:=Λa.trans lp
  have hParam(v:I)(hv:0<v):Icc.convexComb (0:I) t v∈Ioo (0:I) 1:=by
    change 0<((Icc.convexComb (0:I) t v:I):ℝ)∧((Icc.convexComb (0:I) t v:I):ℝ)<1
    have ht0':0<(t:ℝ):=ht0
    have ht1':(t:ℝ)<1:=ht1
    have hv0:0<(v:ℝ):=hv
    have h:0<(v:ℝ)*(t:ℝ)∧(v:ℝ)*(t:ℝ)<1:=
      ⟨mul_pos hv0 ht0',(mul_le_of_le_one_left ht0'.le v.2.2).trans_lt ht1'⟩
    simpa [Icc.coe_convexComb] using h
  refine ⟨Γ,Λ,?_,?_,?_,?_,?_,?_⟩
  · intro v
    dsimp [Γ,Λ];rw [Path.trans_apply,Path.trans_apply];split_ifs
    · exact (hPrefix _).2.2
    · exact hgF _ (hLpE _)
  · intro v hv
    dsimp [Λ];rw [Path.trans_apply];split_ifs with h
    · let u:I:=⟨2*(v:ℝ),by linarith [v.2.1],by linarith⟩
      have hu:0<u:=by change 0<2*(v:ℝ);linarith [show 0<(v:ℝ) from hv.1]
      exact ⟨(hPrefix u).2.1,fun he=>(hOut _ (hParam u hu)).2 (hKJ he)⟩
    · let u:I:=⟨2*(v:ℝ)-1,by linarith,by linarith [v.2.2]⟩
      have hu:u<1:=by change 2*(v:ℝ)-1<1;linarith [show (v:ℝ)<1 from hv.2]
      exact ⟨hlpΩ u hu,(hClO (hlpCl u)).1.2⟩
  · intro v hv
    dsimp [Γ,Λ];rw [Path.trans_apply,Path.trans_apply];split_ifs
    · exact ⟨(hPath _).1.2.2,(hPath _).2.1.2⟩
    · exact ⟨hDW (hgD (hLpE _)),hEW (hLpE _)⟩
  · intro v hv
    dsimp [Γ,Λ];rw [Path.trans_apply,Path.trans_apply];split_ifs with h
    · let u:I:=⟨2*(v:ℝ),by linarith [v.2.1],by linarith⟩
      have hu:0<u:=by change 0<2*(v:ℝ);linarith [show 0<(v:ℝ) from hv]
      let w:=Icc.convexComb (0:I) t u
      have hw:0<w:=(hParam u hu).1
      exact ⟨⟨_,hSameBase (hInside w hw).1,H.symm_apply_apply _⟩,⟨_,(hInside w hw).2,H.symm_apply_apply _⟩⟩
    · exact ⟨hDbase (hgD (hLpE _)),hEbase (hLpE _)⟩
  · intro u hu v hv he
    have hu2:(u:ℝ)≤1/2:=by have h:(u:ℝ)≤1/8:=hu.2;linarith
    have hv2:(v:ℝ)≤1/2:=by have h:(v:ℝ)≤1/8:=hv.2;linarith
    let a:I:=Icc.convexComb (0:I) t ⟨2*(u:ℝ),by linarith [u.2.1],by linarith⟩
    let b:I:=Icc.convexComb (0:I) t ⟨2*(v:ℝ),by linarith [v.2.1],by linarith⟩
    have ha:a∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      constructor
      · exact a.2.1
      · change (a:ℝ)≤1/4
        rw [show (a:ℝ)=2*(u:ℝ)*(t:ℝ) by dsimp [a];simp [Icc.coe_convexComb] <;> ring]
        calc
          2*(u:ℝ)*(t:ℝ)≤2*(u:ℝ)*1:=mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by norm_num) u.2.1)
          _≤1/4:=by have h:(u:ℝ)≤1/8:=hu.2;linarith
    have hb:b∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      constructor
      · exact b.2.1
      · change (b:ℝ)≤1/4
        rw [show (b:ℝ)=2*(v:ℝ)*(t:ℝ) by dsimp [b];simp [Icc.coe_convexComb] <;> ring]
        calc
          2*(v:ℝ)*(t:ℝ)≤2*(v:ℝ)*1:=mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by norm_num) v.2.1)
          _≤1/4:=by have h:(v:ℝ)≤1/8:=hv.2;linarith
    have hEq:Γ₀ a=Γ₀ b:=by
      dsimp [Γ] at he
      rw [Path.trans_apply,Path.trans_apply,dif_pos hu2,dif_pos hv2] at he
      exact he
    have hab:=congrArg Subtype.val (hΓi ha hb hEq)
    have htR:0<(t:ℝ):=ht0
    apply Subtype.ext
    change (u:ℝ)=(v:ℝ)
    have ha':(a:ℝ)=2*(u:ℝ)*(t:ℝ):=by dsimp [a];simp [Icc.coe_convexComb] <;> ring
    have hb':(b:ℝ)=2*(v:ℝ)*(t:ℝ):=by dsimp [b];simp [Icc.coe_convexComb] <;> ring
    rw [ha',hb'] at hab
    exact mul_left_cancel₀ (by norm_num: (2:ℝ)≠0) (mul_right_cancel₀ htR.ne' hab)
  · intro u hu v hv he
    have hu2:(u:ℝ)≤1/2:=by have h:(u:ℝ)≤1/8:=hu.2;linarith
    have hv2:(v:ℝ)≤1/2:=by have h:(v:ℝ)≤1/8:=hv.2;linarith
    let a:I:=Icc.convexComb (0:I) t ⟨2*(u:ℝ),by linarith [u.2.1],by linarith⟩
    let b:I:=Icc.convexComb (0:I) t ⟨2*(v:ℝ),by linarith [v.2.1],by linarith⟩
    have ha:a∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      constructor
      · exact a.2.1
      · change (a:ℝ)≤1/4
        rw [show (a:ℝ)=2*(u:ℝ)*(t:ℝ) by dsimp [a];simp [Icc.coe_convexComb] <;> ring]
        calc
          2*(u:ℝ)*(t:ℝ)≤2*(u:ℝ)*1:=mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by norm_num) u.2.1)
          _≤1/4:=by have h:(u:ℝ)≤1/8:=hu.2;linarith
    have hb:b∈Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩:=by
      constructor
      · exact b.2.1
      · change (b:ℝ)≤1/4
        rw [show (b:ℝ)=2*(v:ℝ)*(t:ℝ) by dsimp [b];simp [Icc.coe_convexComb] <;> ring]
        calc
          2*(v:ℝ)*(t:ℝ)≤2*(v:ℝ)*1:=mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by norm_num) v.2.1)
          _≤1/4:=by have h:(v:ℝ)≤1/8:=hv.2;linarith
    have hEq:Λ₀ a=Λ₀ b:=by
      dsimp [Λ] at he
      rw [Path.trans_apply,Path.trans_apply,dif_pos hu2,dif_pos hv2] at he
      exact he
    have hab:=congrArg Subtype.val (hΛi ha hb hEq)
    have htR:0<(t:ℝ):=ht0
    apply Subtype.ext
    change (u:ℝ)=(v:ℝ)
    have ha':(a:ℝ)=2*(u:ℝ)*(t:ℝ):=by dsimp [a];simp [Icc.coe_convexComb] <;> ring
    have hb':(b:ℝ)=2*(v:ℝ)*(t:ℝ):=by dsimp [b];simp [Icc.coe_convexComb] <;> ring
    rw [ha',hb'] at hab
    exact mul_left_cancel₀ (by norm_num: (2:ℝ)≠0) (mul_right_cancel₀ htR.ne' hab)
end GeneralMultibrot.ActualDLRealAttachment
