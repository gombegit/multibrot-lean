/-  Fixed root exterior comparison, valid for arbitrary positive
root period. All transport takes place in the SAME finite marked
plane, then the full homotopy square is retracted to the exterior
of all root collars. -/
module
public import GeneralMultibrot.ActualB14MultiRootInnerAlignment
public import GeneralMultibrot.ActualB14MultiRootPeripheralCalibration
public import GeneralMultibrot.ActualB14SidePcExComparisonInputs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 9500000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l Bnd:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l Bnd δ)(S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

structure ActualFixedRootExterior where
  E:ℂ≃ₜℂ
  β:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic E β
  inside:∀i<p 0,∀z,‖S.χ 0 i z‖≤1→E z=(T.χ 0 i).symm (S.χ 0 i z)
  invinside:∀i<p 0,∀z,‖T.χ 0 i z‖≤1→E.symm z=(S.χ 0 i).symm (T.χ 0 i z)
  high:∀t≥δ,∀A:ℝ,E (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A)
  omega:∀k<p (l*0+1),Lnd (positivePostcritical d b)ᶜ (E∘S.ω 0 k) (T.ω 0 k)

include B

lemma actual_side_root_high_outside {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)
    (hc:c∈multibrotSet d){t:ℝ}(ht:δ≤t)(i:ℕ)(hi:i<p 0)(A:ℝ):
    r≤‖U.χ 0 i (directPhysicalStrip hd c (t,A))‖:=by
  by_contra! h
  have he:=U.root i hi _ h
  rw[directPhysicalStrip_green hd hc (B.δpos.trans_le ht)] at he
  linarith

lemma actual_side_root_p0_pos:0<p (l*0):=by simpa using B.root
lemma actual_side_root_p1_pos:0<p (l*0+1):=by simpa using B.root.trans (B.mono (show 0<1 by omega))

lemma actual_side_root_high_start {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)
    (hc:c∈multibrotSet d)(k i:ℕ)(hi:i<p 0):r≤‖U.χ 0 i (actualSideStart hd c δ k)‖:=by
  apply actual_side_root_high_outside B U hc _ i hi
  calc δ=1*δ:=by ring
    _≤(d:ℝ)^k*δ:=mul_le_mul_of_nonneg_right (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))) B.δpos.le

lemma actual_root_outer_path {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ){k:ℕ}(hk:k<p (l*0+1)):
    FullPath {z:ℂ|∀i:Fin (p 0),1≤‖U.χ 0 i.val z‖}
      (actualSideStart hd c δ k) ((U.χ 0 (k%p 0)).symm 1) (U.ω 0 k):=by
  have h:=U.ω_pth 0 k hk
  simp only[Nat.mul_zero] at h
  exact ⟨h.1,fun t ht i=>U.root_ω_outside k hk i.val i.isLt t ht,h.2.2.1,h.2.2.2⟩

lemma actual_root_exterior_positive {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)(hr:1<r)(hΛ:r≤Λ):
    {z:ℂ|∀i:Fin (p 0),1≤‖U.χ 0 i.val z‖}⊆(positivePostcritical d c)ᶜ:=by
  intro z hz hBad
  obtain ⟨k,rfl⟩:=hBad
  have h:=U.orb 0 k
  simp only[Nat.mul_zero] at h
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have hh:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  have hm:=le_mul_of_one_le_left (norm_nonneg (U.χ 0 (k%p 0) (criticalOrbit d c (k+1)))) hΛ1
  have he:=hz ⟨k%p 0,Nat.mod_lt _ B.root⟩
  change 1≤‖U.χ 0 (k%p 0) (criticalOrbit d c (k+1))‖ at he
  exact not_lt_of_ge he (hm.trans_lt (h.trans_lt hh))

theorem actual_fixed_root_exterior_comparison (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hr:1<r)(hΛ:r≤Λ)(hCmp:ActualGeneralCmp S T):Nonempty (ActualFixedRootExterior S T):=by
  classical
  obtain ⟨F,hF,hFext,hFm,hFC⟩:=hCmp 0
  obtain ⟨β,hFβ⟩:=hF.1
  let I:=Fin (p 0)
  let χ: I→ℂ≃ₜℂ:=fun i=>S.χ 0 i.val
  let ψ: I→ℂ≃ₜℂ:=fun i=>T.χ 0 i.val
  let OA:={z:ℂ|∀i:I,1≤‖χ i z‖}
  let OB:={z:ℂ|∀i:I,1≤‖ψ i z‖}
  let PA:= (range (fun i:I=>(χ i).symm 0))ᶜ
  let PB:= (range (fun i:I=>(ψ i).symm 0))ᶜ
  have hp:p 0≤p (l*0+1):=by simpa using B.mono.monotone (show 0≤1 by omega)
  have hχ0(i:I):(χ i).symm 0=actualSideMark d a i.val:=by
    apply (χ i).injective;rw[(χ i).apply_symm_apply];exact (S.zero 0 i.val (by simpa using i.isLt)).symm
  have hψ0(i:I):(ψ i).symm 0=actualSideMark d b i.val:=by
    apply (ψ i).injective;rw[(ψ i).apply_symm_apply];exact (T.zero 0 i.val (by simpa using i.isLt)).symm
  have hF0(i:I):F ((χ i).symm 0)=(ψ i).symm 0:=by rw[hχ0,hψ0];exact hFm _ (i.isLt.trans_le hp)
  have hAcent:OA⊆PA:=by
    intro z hz hz'
    obtain ⟨i,hi⟩:=hz'
    have h:=hz i;rw[←hi,(χ i).apply_symm_apply,norm_zero] at h;linarith
  have hBcent:OB⊆PB:=by
    intro z hz hz'
    obtain ⟨i,hi⟩:=hz'
    have h:=hz i;rw[←hi,(ψ i).apply_symm_apply,norm_zero] at h;linarith
  have hPA:PA=(finitePostcritical d a (p 0))ᶜ:=by
    apply congrArg (fun X:Set ℂ=>Xᶜ)
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val+1,⟨by omega,by omega⟩,hχ0 i |>.symm⟩
    · rintro ⟨k,hk,rfl⟩
      have hk1:=hk.1
      have hk2:=hk.2
      let i:I:=⟨k-1,by omega⟩
      exact ⟨i,by change (χ i).symm 0=_;rw[hχ0];exact congrArg (criticalOrbit d a) (show i.val+1=k by dsimp[i];omega)⟩
  have hPB:PB=(finitePostcritical d b (p 0))ᶜ:=by
    apply congrArg (fun X:Set ℂ=>Xᶜ)
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val+1,⟨by omega,by omega⟩,hψ0 i |>.symm⟩
    · rintro ⟨k,hk,rfl⟩
      have hk1:=hk.1
      have hk2:=hk.2
      let i:I:=⟨k-1,by omega⟩
      exact ⟨i,by change (ψ i).symm 0=_;rw[hψ0];exact congrArg (criticalOrbit d b) (show i.val+1=k by dsimp[i];omega)⟩
  have hQPA:(positivePostcritical d a)ᶜ⊆PA:=by rw[hPA];exact compl_subset_compl.2 (finitePostcritical_subset_positive d a _)
  have hQPB:(positivePostcritical d b)ᶜ⊆PB:=by rw[hPB];exact compl_subset_compl.2 (finitePostcritical_subset_positive d b _)
  have hWidePB:(finitePostcritical d b (p (l*0+1)))ᶜ⊆PB:=by
    rw[hPB];apply compl_subset_compl.2
    rintro z ⟨k,hk,rfl⟩;exact ⟨k,⟨hk.1,hk.2.trans hp⟩,rfl⟩
  have hDisA:Pairwise fun i j:I=>Disjoint {z:ℂ|‖χ i z‖<r} {z:ℂ|‖χ j z‖<r}:=by
    intro i j hij
    exact disjoint_left.2 (fun z hi hj=>not_lt_of_ge
      (S.sib 0 i.val (by simpa using i.isLt) j.val (by simpa using j.isLt) (fun e=>hij (Fin.ext e)) z hi) hj)
  have hDisB:Pairwise fun i j:I=>Disjoint {z:ℂ|‖ψ i z‖<r} {z:ℂ|‖ψ j z‖<r}:=by
    intro i j hij
    exact disjoint_left.2 (fun z hi hj=>not_lt_of_ge
      (T.sib 0 i.val (by simpa using i.isLt) j.val (by simpa using j.isLt) (fun e=>hij (Fin.ext e)) z hi) hj)
  have hQC_A(i:I):∃γ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (χ i) γ:=
    (S.qc 0 i.val (by simpa using i.isLt)).1
  have hQC_B(i:I):∃γ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (ψ i) γ:=
    (T.qc 0 i.val (by simpa using i.isLt)).1
  obtain ⟨Sa,Tb,G,βG,hG,hGin,hGF,A,J,hA,hJ⟩:=
    actual_multi_root_inner_alignment χ ψ hr F hFβ hQC_A hQC_B hDisA hDisB hF0
  have hGi(i:I)(z:ℂ)(hz:‖ψ i z‖≤1):G.symm z=(χ i).symm (ψ i z):=by
    apply G.injective
    rw[G.apply_symm_apply,hGin i _ (by simpa using hz),(χ i).apply_symm_apply,(ψ i).symm_apply_apply]
  let H:ℝ × ℂ→ℂ:=fun x=>J.P (x.1,F (A.P x))
  have hHc:ContinuousOn H (I₁×ˢ(univ:Set ℂ)):=J.contP.comp
    (continuous_fst.continuousOn.prodMk (F.continuous.continuousOn.comp A.contP (mapsTo_univ _ _)))
    (fun x hx=>⟨hx.1,mem_univ _⟩)
  have hH0(z:ℂ):H (0,z)=F z:=by dsimp[H];rw[A.start,J.start]
  have hH1(z:ℂ):H (1,z)=G z:=by dsimp[H];rw[A.finish,J.finish,hGF]
  have hHmark(s:ℝ)(hs:s∈I₁)(i:I):H (s,(χ i).symm 0)=(ψ i).symm 0:=by dsimp[H];rw[hA s hs i,hF0,hJ s hs i]
  have hHmap(s:ℝ)(hs:s∈I₁):MapsTo (fun z=>H (s,z)) PA PB:=by
    intro z hz he
    obtain ⟨i,hi⟩:=he
    have h: H (s,z)=H (s,(χ i).symm 0):=hi.symm.trans (hHmark s hs i).symm
    exact hz ⟨i,(A.inj s hs (F.injective (J.inj s hs h))).symm⟩
  have hHhigh(s:ℝ)(hs:s∈I₁)(t:ℝ)(ht:δ≤t)(v:ℝ):
      H (s,directPhysicalStrip hd a (t,v))=directPhysicalStrip hd b (t,v):=by
    dsimp[H]
    rw[A.out s hs _ (fun he=>by obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact not_lt_of_ge (actual_side_root_high_outside B S ha ht i.val i.isLt v) hi),
      hFext t ht v,
      J.out s hs _ (fun he=>by obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact not_lt_of_ge (actual_side_root_high_outside B T hb ht i.val i.isLt v) hi)]
  have hHeight(k:ℕ):δ≤(d:ℝ)^k*δ:=by
    simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))) B.δpos.le
  have hHigh(k:ℕ)(s:ℝ)(hs:s∈I₁):H (s,actualSideStart hd a δ k)=actualSideStart hd b δ k:=
    hHhigh s hs _ (hHeight k) 0
  have hGhigh(t:ℝ)(ht:δ≤t)(v:ℝ):G (directPhysicalStrip hd a (t,v))=directPhysicalStrip hd b (t,v):=by
    rw[←hH1];exact hHhigh 1 oI t ht v
  have hGmap:MapsTo G OA OB:=by
    intro z hz i
    by_contra! he
    have h:=hGi i (G z) he.le
    rw[G.symm_apply_apply] at h
    have e:χ i z=ψ i (G z):=(congrArg (χ i) h).trans ((χ i).apply_symm_apply _)
    exact not_lt_of_ge (hz i) (e.symm ▸ he)
  -- All finite-prefix relative squares are preserved by H if
  -- both endpoints are genuine high starts or a root mark.
  have hIso{f:ℝ→ℂ}(hf:ContinuousOn f I₁)(hm:MapsTo f I₀ PA)
      (he:∀s∈I₁,H (s,f 0)=F (f 0)∧H (s,f 1)=F (f 1)):
      Lnd PB (F∘f) (G∘f):=by
    refine ⟨fun x=>H (x.1,f x.2),hHc.comp
      (continuousOn_fst.prodMk (hf.comp continuous_snd.continuousOn (fun x hx=>hx.2)))
      (fun x hx=>⟨hx.1,mem_univ _⟩),fun x hx=>hHmap _ hx.1 (hm hx.2),?_,he⟩
    intro t ht;exact ⟨hH0 _,hH1 _⟩
  have hFmap:MapsTo F PA PB:=by
    intro z hz
    rw[←hH0]
    exact hHmap 0 zI hz
  let f:I→ℝ→ℂ:=fun i=>G∘S.ω 0 i.val
  let g:I→ℝ→ℂ:=fun i=>T.ω 0 i.val
  have hFpth(i:I):FullPath OB (actualSideStart hd b δ i.val) ((ψ i).symm 1) (f i):=by
    have h:= (actual_root_outer_path B S (i.isLt.trans_le hp)).compOn G.continuous.continuousOn hGmap
    have hi:i.val%p 0=i.val:=Nat.mod_eq_of_lt i.isLt
    rw[hi] at h
    change FullPath OB (G (actualSideStart hd a δ i.val)) (G ((χ i).symm 1)) (f i) at h
    rw[actualSideStart,hGhigh _ (hHeight i.val) 0,hGin i _ (by simp),(χ i).apply_symm_apply] at h
    exact h
  have hGpth(i:I):FullPath OB (actualSideStart hd b δ i.val) ((ψ i).symm 1) (g i):=by
    simpa only[g,Nat.mod_eq_of_lt i.isLt] using actual_root_outer_path B T (i.isLt.trans_le hp)
  let radial(i:I)(t:ℝ):ℂ:=(ψ i).symm ((1-t:ℝ):ℂ)
  have hTail(i:I):Lnd PB (join (f i) (radial i)) (join (g i) (radial i)):=by
    have hSclass: Lnd PA (join (S.ω 0 i.val) (fun t=>(χ i).symm ((1-t:ℝ):ℂ))) (S.Eaux 0 i.val):=by
      rw[hPA];simpa only[Nat.mul_zero] using S.tail 0 i.val (by simpa using i.isLt)
    have hTclass: Lnd PB (join (g i) (radial i)) (T.Eaux 0 i.val):=by
      rw[hPB];simpa only[Nat.mul_zero] using T.tail 0 i.val (by simpa using i.isLt)
    have hC:= (hSclass.comp F.continuous hFmap).trans
      (((hFC 0 le_rfl i.val (i.isLt.trans_le hp)).2.1.mono hWidePB).trans hTclass.symm)
    let u:=join (S.ω 0 i.val) (fun t=>(χ i).symm ((1-t:ℝ):ℂ))
    have hU:ContinuousOn u I₁:=by
      obtain ⟨Q,hQc,hQm,hQe,hQf⟩:=hSclass
      exact (hQc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨zI,ht⟩)).congr
        (fun t ht=>(hQe t ht).1.symm)
    have hM:MapsTo u I₀ PA:=by
      obtain ⟨Q,hQc,hQm,hQe,hQf⟩:=hSclass
      intro t ht
      unfold u;rw[←(hQe t (landed_sub ht)).1]
      exact hQm ⟨zI,ht⟩
    have hIsoU:=hIso hU hM (fun s hs=>by
      constructor
      · unfold u;rw[join_zero,(S.ω_pth 0 i.val (i.isLt.trans_le hp)).2.2.1,hHigh _ s hs]
        exact (hFext _ (hHeight i.val) 0).symm
      · unfold u;rw[join_one,sub_self,ofReal_zero,hHmark s hs,hF0])
    have hRad:∀t∈I₁,G ((χ i).symm ((1-t:ℝ):ℂ))=radial i t:=by
      intro t ht
      rw[hGin i ((χ i).symm ((1-t:ℝ):ℂ)) (by simp only[(χ i).apply_symm_apply,norm_real,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤1-t by linarith[ht.2])];linarith[ht.1]),(χ i).apply_symm_apply]
    apply (hIsoU.symm.trans hC).congr
    · intro t ht
      change G (u t)=join (f i) (radial i) t
      by_cases e:t≤1/2
      · simp only[u,GeneralMultibrot.ActualB13LandedPathClass.join,if_pos e,f,Function.comp_apply]
      · simp only[u,GeneralMultibrot.ActualB13LandedPathClass.join,if_neg e]
        exact hRad (2*t-1) ⟨by linarith,by linarith[ht.2]⟩
    · intro t ht;rfl
  have hPer(i:I):(ψ i)⁻¹'roundPeripheral false⊆PB:=by
    intro z hz
    change ψ i z≠0∧‖ψ i z‖≤1 at hz
    rintro ⟨j,hj⟩
    by_cases e:j=i
    · subst j;exact hz.1 (by rw[←hj,(ψ i).apply_symm_apply])
    · have hZ:‖ψ j z‖<r:=by rw[←hj,(ψ j).apply_symm_apply,norm_zero];exact zero_lt_one.trans hr
      exact disjoint_left.1 (hDisB e) hZ (hz.2.trans_lt hr)
  have hPerLoop(i:I):∃b:ℝ→ℂ,FullPath ((ψ i)⁻¹'roundPeripheral false) ((ψ i).symm 1) ((ψ i).symm 1) b∧
      Lnd PB (f i) (join (g i) b):=by
    let U:={z:ℂ|‖ψ i z‖<1}
    have hU:IsOpen U:=isOpen_lt (ψ i).continuous.norm continuous_const
    have hUV:U∩PB⊆(ψ i)⁻¹'roundPeripheral false:=by
      intro z hz
      exact ⟨fun e=>hz.2 ⟨i,(ψ i).injective ((ψ i).apply_symm_apply 0 |>.trans e.symm)⟩,hz.1.le⟩
    have hRad:LandedPath ((ψ i)⁻¹'roundPeripheral false) ((ψ i).symm 1) ((ψ i).symm 0) (radial i):=by
      refine ⟨(ψ i).symm.continuous.continuousOn.comp (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn (mapsTo_univ _ _),?_,by simp[radial],by simp[radial]⟩
      intro t ht
      change ψ i ((ψ i).symm ((1-t:ℝ):ℂ))≠0∧‖ψ i ((ψ i).symm ((1-t:ℝ):ℂ))‖≤1
      rw[(ψ i).apply_symm_apply]
      exact ⟨Complex.ofReal_ne_zero.2 (by linarith[ht.2]),by rw[norm_real,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤1-t by linarith[ht.2])];linarith[ht.1]⟩
    exact actual_PcEx_landed_suffix_peripheral ((hFpth i).mono hBcent) ((hGpth i).mono hBcent)
      hRad (hPer i) hU (by simp[U]) hUV (hTail i)
  choose bLoop hBL hBC using hPerLoop
  obtain ⟨L,βL,hL,hLIn,hLOut,hBase,K,hKmark⟩:=actual_multi_root_calibrate_peripherals ψ hr hDisB hQC_B
    (fun i=>actualSideStart hd b δ i.val) (fun i j=>actual_side_root_high_start B T hb i.val j.val j.isLt)
    f g bLoop (fun i=>(hFpth i).mono hBcent) (fun i=>(hGpth i).mono hBcent) hBL hBC
  let E:=G.trans L
  obtain ⟨γ,hE,_⟩:=actual_qc_comp_bound hL hG
  have hEin(i:I)(z:ℂ)(hz:‖χ i z‖≤1):E z=(ψ i).symm (χ i z):=by
    change L (G z)=_;rw[hGin i z hz,hLIn i _ (by simpa using hz)]
  have hEii(i:I)(z:ℂ)(hz:‖ψ i z‖≤1):E.symm z=(χ i).symm (ψ i z):=by
    apply E.injective
    rw[E.apply_symm_apply,hEin i _ (by simpa using hz),(χ i).apply_symm_apply,(ψ i).symm_apply_apply]
  have hEhigh:∀t≥δ,∀v:ℝ,E (directPhysicalStrip hd a (t,v))=directPhysicalStrip hd b (t,v):=by
    intro t ht v
    change L (G (directPhysicalStrip hd a (t,v)))=_
    rw[hGhigh t ht v,hLOut _ (fun i=>actual_side_root_high_outside B T hb ht i.val i.isLt v)]
  have hEm:MapsTo E OA OB:=by
    intro z hz i
    by_contra! he
    have h:=hEii i (E z) he.le
    rw[E.symm_apply_apply] at h
    have e:χ i z=ψ i (E z):=(congrArg (χ i) h).trans ((χ i).apply_symm_apply _)
    exact not_lt_of_ge (hz i) (e.symm ▸ he)
  have hBase'(i:I):Lnd OB (E∘S.ω 0 i.val) (T.ω 0 i.val):=by
    have h:=actual_root_outer_path B S (i.isLt.trans_le hp)
    have h' := h.compOn E.continuous.continuousOn hEm
    exact actual_multi_root_retract_class ψ hr hDisB
      ⟨h'.1,h'.2.1,rfl,rfl⟩ ⟨(hGpth i).1,(hGpth i).2.1,rfl,rfl⟩ (by simpa[f,g,E,Function.comp_def] using hBase i)
  refine ⟨⟨E,γ,hE,fun i hi=>hEin ⟨i,hi⟩,fun i hi=>hEii ⟨i,hi⟩,hEhigh,?_⟩⟩
  intro k hk
  let i:I:=⟨k%p 0,Nat.mod_lt _ B.root⟩
  have hi:i.val<p (l*0+1):=i.isLt.trans_le hp
  let s:=join (S.ω 0 i.val) (reversePath (S.ω 0 k))
  let t:=join (T.ω 0 i.val) (reversePath (T.ω 0 k))
  have hMod:i.val%p (l*0)=k%p (l*0):=by simp[Nat.mod_mod,i]
  have hiMod:i.val%p 0=i.val:=Nat.mod_eq_of_lt i.isLt
  have hs:FullPath OA (actualSideStart hd a δ i.val) (actualSideStart hd a δ k) s:=by
    have h1:=actual_root_outer_path B S hi
    have h2:=actual_root_outer_path B S hk
    rw[hiMod] at h1
    exact h1.cat h2.reverse
  have ht:FullPath OB (actualSideStart hd b δ i.val) (actualSideStart hd b δ k) t:=by
    have h1:=actual_root_outer_path B T hi
    have h2:=actual_root_outer_path B T hk
    rw[hiMod] at h1
    exact h1.cat h2.reverse
  have hSclass: Lnd PA s (S.w 0 i.val k):=(S.loop 0 i.val hi k hk hMod).mono hQPA
  have hTclass: Lnd PB t (T.w 0 i.val k):=(T.loop 0 i.val hi k hk hMod).mono hQPB
  have hFclass: Lnd PB (F∘s) t:=(hSclass.comp F.continuous hFmap).trans
    ((((hFC 0 le_rfl i.val hi).2.2 k hk hMod).mono hWidePB).trans hTclass.symm)
  have hIsoS:=hIso hs.1 (hs.2.1.mono_left landed_sub |>.mono_right hAcent) (fun u hu=>by
    rw[hs.2.2.1,hs.2.2.2,hHigh _ u hu,hHigh _ u hu]
    exact ⟨(hFext _ (hHeight i.val) 0).symm,(hFext _ (hHeight k) 0).symm⟩)
  let Ht:ℝ×ℝ→ℂ:=fun z=>K.P (z.1,G (s z.2))
  have hKt:ContinuousOn Ht (I₁×ˢI₁):=K.contP.comp
    (continuousOn_fst.prodMk (G.continuous.continuousOn.comp (hs.1.comp continuous_snd.continuousOn (fun z hz=>hz.2)) (mapsTo_univ _ _)))
    (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hKm:MapsTo Ht (I₁×ˢI₀) PB:=by
    rintro z hz ⟨j,hj⟩
    have h:=K.inj _ hz.1 (hj.symm.trans (hKmark j _ hz.1).symm)
    exact hBcent (hGmap (hs.2.1 (landed_sub hz.2))) ⟨j,h.symm⟩
  have hLclass:Lnd PB (G∘s) (E∘s):=by
    refine ⟨Ht,hKt,hKm,fun u hu=>⟨K.start _,K.finish _⟩,?_⟩
    intro u hu
    dsimp only [Ht,Function.comp_apply]
    rw[hs.2.2.1,hs.2.2.2,actualSideStart,actualSideStart,hGhigh _ (hHeight i.val) 0,hGhigh _ (hHeight k) 0]
    constructor <;> apply K.out u hu _ <;>
      intro he <;> obtain ⟨j,hj⟩:=mem_iUnion.1 he <;>
      first | exact not_lt_of_ge (actual_side_root_high_start B T hb i.val j.val j.isLt) hj
            | exact not_lt_of_ge (actual_side_root_high_start B T hb k j.val j.isLt) hj
  have hClass:=hLclass.symm.trans (hIsoS.symm.trans hFclass)
  have hS' := hs.compOn E.continuous.continuousOn hEm
  have hW:Lnd OB (E∘s) t:=actual_multi_root_retract_class ψ hr hDisB
      ⟨hS'.1,hS'.2.1,rfl,rfl⟩ ⟨ht.1,ht.2.1,rfl,rfl⟩ hClass
  have h1:=actual_root_outer_path B S hi
  have h2:=actual_root_outer_path B T hi
  rw[hiMod] at h1 h2
  exact (actual_root_family_from_base_and_w E.continuous hEm
    h1 (actual_root_outer_path B S hk) h2 (actual_root_outer_path B T hk)
    (hBase' i) hW).mono (actual_root_exterior_positive B T hr hΛ)

end GeneralMultibrot.ActualB14PieceQc
