/-
Private general-degree Multibrot AL3.0. Actual injective disk
compression fixing an ordinary open neighborhood of the entire
compact core. Piecewise strictly increasing radial contraction
descends through the exact physical cyclic annular chart.
This preserves simultaneous disjoint horizontal representatives,
all actual compact contact times, and proper end classes.
-/
module
public import GeneralMultibrot.CanonicalDiskCompression

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover (strip_period_int)
open GeneralMultibrot.AnnularMarking (strip_add_int_deck)
set_option maxHeartbeats 2200000

def strictCompressRad (a κ:ℝ)(t:I)(r:ℝ):ℝ :=
  (1-(t:ℝ)+(t:ℝ)*κ)*r+(t:ℝ)*(1-κ)*min r a

def strictCompressStrip (a κ:ℝ)(t:I)(z:ℂ):ℂ :=
  (strictCompressRad a κ t z.re:ℂ)+(z.im:ℂ)*Complex.I

lemma strictCompressStrip_cont (a κ:ℝ):
    Continuous (fun q : I × ℂ => strictCompressStrip a κ q.1 q.2):=by
  unfold strictCompressStrip strictCompressRad
  fun_prop

lemma strictCompressRad_strict {a κ:ℝ}(hκ:0<κ)(hκ₁:κ≤1)(t:I):
    StrictMono (strictCompressRad a κ t):=by
  intro x y hxy
  have ht:0≤(t:ℝ):=t.2.1
  have ht₁:(t:ℝ)≤1:=t.2.2
  have hpos:0<1-(t:ℝ)+(t:ℝ)*κ:=by
    by_cases h:(t:ℝ)=0
    · rw [h];norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht₁) (mul_pos (lt_of_le_of_ne ht (Ne.symm h)) hκ)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy hpos)
    (mul_le_mul_of_nonneg_left (min_le_min_right a hxy.le) (mul_nonneg ht (sub_nonneg.mpr hκ₁)))

lemma strictCompressStrip_mem {h a κ:ℝ}(ha:0<a)(hκ:0<κ)(hκ₁:κ≤1){z:ℂ}
    (hz:z∈verticalStrip h)(t:I):strictCompressStrip a κ t z∈verticalStrip h:=by
  have ht:0≤(t:ℝ):=t.2.1
  have ht₁:(t:ℝ)≤1:=t.2.2
  have hPos:0<1-(t:ℝ)+(t:ℝ)*κ:=by
    by_cases h:(t:ℝ)=0
    · rw [h];norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht₁) (mul_pos (lt_of_le_of_ne ht (Ne.symm h)) hκ)
  have hNon:0≤(t:ℝ)*(1-κ):=mul_nonneg ht (sub_nonneg.mpr hκ₁)
  have hle:strictCompressRad a κ t z.re≤z.re:=by
    calc
      _ ≤ (1-(t:ℝ)+(t:ℝ)*κ)*z.re+(t:ℝ)*(1-κ)*z.re :=
        by
          dsimp [strictCompressRad]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hNon) _
      _ = _ :=by ring
  have hP:0<strictCompressRad a κ t z.re:=
    add_pos_of_pos_of_nonneg (mul_pos hPos hz.1) (mul_nonneg hNon (lt_min hz.1 ha).le)
  exact ⟨by simpa [strictCompressStrip] using hP,by simpa [strictCompressStrip] using hle.trans_lt hz.2⟩

lemma strictCompressStrip_fixed {a κ:ℝ}{z:ℂ}(hz:z.re≤a)(t:I):
    strictCompressStrip a κ t z=z:=by
  dsimp [strictCompressStrip,strictCompressRad]
  rw [min_eq_left hz,show (1-(t:ℝ)+(t:ℝ)*κ)*z.re+(t:ℝ)*(1-κ)*z.re=z.re by ring]
  exact Complex.re_add_im _

lemma strictCompressStrip_deck (a κ:ℝ)(t:I)(z:ℂ)(n:ℤ):
    strictCompressStrip a κ t (z+(n:ℂ)*Complex.I)=strictCompressStrip a κ t z+(n:ℂ)*Complex.I:=by
  simp [strictCompressStrip,Complex.mul_im,Complex.mul_re]
  push_cast
  ring

lemma strictCompressStrip_zero (a κ:ℝ)(z:ℂ):strictCompressStrip a κ 0 z=z:=by
  simpa [strictCompressStrip,strictCompressRad] using Complex.re_add_im z

lemma strictCompressStrip_one_upper {h a κ:ℝ}(ha:0<a)(hκ:0<κ)(hκ₁:κ≤1){z:ℂ}(hz:z∈verticalStrip h):
    (strictCompressStrip a κ 1 z).re≤a+κ*h:=by
  have h₀:(1-κ)*min z.re a≤(1-κ)*a:=mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hκ₁)
  have h₁:κ*z.re≤κ*h:=mul_le_mul_of_nonneg_left hz.2.le hκ.le
  have h₂:(1-κ)*a≤a:=by nlinarith [mul_nonneg ha.le hκ.le]
  simp [strictCompressStrip,strictCompressRad]
  linarith

structure InjectiveDiskCompression (U K O:Set ℂ) where
  H:C(I×U,U)
  atZero:∀z:U,H (0,z)=z
  final:∀z:U,(H (1,z):ℂ)∈O
  inj:∀t:I,Injective (fun z:U=>H (t,z))
  preserve:∀(t:I)(z:U),(z:ℂ)∉K→(H (t,z):ℂ)∉K
  fixed:Set ℂ
  fixedOpen:IsOpen fixed
  coversK:K⊆fixed
  eqOn:∀(t:I)(z:U),(z:ℂ)∈fixed→H (t,z)=z

/-- Actual globally injective contraction of an open simply
connected disk into an arbitrary given neighborhood of the
completely marked compact full core. -/
theorem actual_injective_disk_compression {U K O:Set ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:IsBounded U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hKU:K⊆U)(hO:IsOpen O)(hKO:K⊆O):
    Nonempty (InjectiveDiskCompression U K O):=by
  classical
  obtain ⟨R,h,A,hs,hFib,_,hLow,hOnto⟩ :=
    actual_annular_chart hU hUs hUb hK hKc hKf hKn hKU
  obtain ⟨δ,hδ,hδO⟩ := hLow O (hO.mem_nhdsSet.mpr hKO)
  let a := min h δ/4
  have ha : 0<a := div_pos (lt_min A.pos hδ) (by norm_num)
  have hah : a<h := by dsimp [a];linarith [min_le_left h δ,A.pos,lt_min A.pos hδ]
  let κ:=a/h
  have hκ:0<κ:=div_pos ha A.pos
  have hκ₁:κ≤1:=(div_le_one₀ A.pos).mpr hah.le
  have haδ:2*a<δ:=by dsimp [a];linarith [min_le_right h δ,hδ,lt_min A.pos hδ]
  let V := U\K
  have hV : IsOpen V := hU.sdiff hK.isClosed
  let p : verticalStrip h→V := A.maps.restrict
  have hps : Surjective p := fun y=>by
    obtain ⟨z,hz,he⟩ := hs y y.2
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hpc : Continuous p := A.cover.continuous
  have hpo : IsOpenMap p := A.cover.isOpenMap
  have hpquot : IsOpenQuotientMap p := ⟨hps,hpc,hpo⟩
  choose g hg using hps
  let F : I×V→ℂ := fun q=>R (strictCompressStrip a κ q.1 (g q.2))
  have hFp : ∀ t : I,∀ z : verticalStrip h,F (t,p z)=R (strictCompressStrip a κ t z) := by
    intro t z
    have hpeq : R (g (p z):ℂ)=R (z:ℂ) := congrArg Subtype.val (hg (p z))
    obtain ⟨n,hn⟩ := hFib _ z.2 _ (g (p z)).2 hpeq.symm
    change R (strictCompressStrip a κ t (g (p z):ℂ))=_
    rw [hn,strictCompressStrip_deck,strip_period_int A.period (strictCompressStrip_mem ha hκ hκ₁ z.2 t) n]
  have hFc : Continuous F := (IsOpenQuotientMap.id.prodMap hpquot).isQuotientMap.continuous_iff.mpr (by
    have h1 : Continuous (fun q : I × verticalStrip h =>strictCompressStrip a κ q.1 (q.2:ℂ)) :=
      (strictCompressStrip_cont a κ).comp (continuous_id.prodMap continuous_subtype_val)
    have h2 : Continuous (fun q : I × verticalStrip h =>R (strictCompressStrip a κ q.1 (q.2:ℂ))) :=
      A.holo.continuousOn.comp_continuous h1 (fun q=>strictCompressStrip_mem ha hκ hκ₁ q.2.2 q.1)
    exact h2.congr (fun q=>(hFp q.1 q.2).symm))
  have hFm : ∀ t : I,∀ v : V,F (t,v)∈V := fun t v=>A.maps (strictCompressStrip_mem ha hκ hκ₁ (g v).2 t)
  let H : I×U→ℂ := fun q=>if hz : (q.2:ℂ)∈K then (q.2:ℂ) else F (q.1,⟨q.2, q.2.2,hz⟩)
  have hHm : ∀ q,H q∈U := by
    intro q
    dsimp [H]
    split_ifs with hh
    · exact q.2.2
    · exact (hFm q.1 ⟨q.2,q.2.2,hh⟩).1
  obtain ⟨W,hW,hWsmall⟩ := hOnto a ha
  obtain ⟨W',hW'o,hKW',hWW⟩ := mem_nhdsSet_iff_exists.mp hW
  have hHfixed : ∀ t : I,∀ z : U,(z:ℂ)∈W'→H (t,z)=z := by
    intro t z hz
    by_cases hzK : (z:ℂ)∈K
    · simp [H,hzK]
    · let v : V := ⟨z,z.2,hzK⟩
      obtain ⟨w,hw,hwz⟩ := hWsmall ⟨hWW hz,v.2⟩
      have hw' : w∈verticalStrip h := ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩
      have hwp : p ⟨w,hw'⟩=v := Subtype.ext hwz
      change (if hz : (z:ℂ)∈K then (z:ℂ) else F (t,⟨z,z.2,hz⟩))=z
      rw [dif_neg hzK]
      change F (t,v)=z
      rw [←hwp,hFp,strictCompressStrip_fixed (hw.2.le.trans (min_le_left _ _)),hwz]
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hz : (q.2:ℂ)∈K
    · have hev : ∀ᶠ q' : I×U in 𝓝 q,(q'.2:ℂ)∈W' :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (hW'o.mem_nhds (hKW' hz))
      exact ((continuous_subtype_val.comp continuous_snd).continuousAt.congr
        (hev.mono fun q' hq'=>(hHfixed q'.1 q'.2 hq').symm))
    · let D : Set (I×U) := {q : I×U | (q.2:ℂ)∉K}
      have hDo : IsOpen D := hK.isClosed.isOpen_compl.preimage (continuous_subtype_val.comp continuous_snd)
      have hD : q∈D := hz
      have hH : ContinuousOn H D := by
        rw [continuousOn_iff_continuous_restrict]
        have hc : Continuous (fun q : D=>(q.1.1,(⟨q.1.2,q.1.2.2,q.2⟩:V))) :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
        exact (hFc.comp hc).congr (fun q=>by dsimp [H];rw [dif_neg (show (q.1.2:ℂ)∉K from q.2)])
      exact hH.continuousAt (hDo.mem_nhds hD)
  let HH : C(I×U,U) := ⟨fun q=>⟨H q,hHm q⟩,hHc.subtype_mk _⟩
  refine ⟨⟨HH,?_,?_,?_,?_,W',hW'o,hKW',fun t z hz=>Subtype.ext (hHfixed t z hz)⟩⟩
  · intro z
    apply Subtype.ext
    change H (0,z)=z
    by_cases hz : (z:ℂ)∈K
    · simp [H,hz]
    · let v : V := ⟨z,z.2,hz⟩
      dsimp [H]
      rw [dif_neg hz]
      change F (0,v)=z
      rw [←hg v,hFp,strictCompressStrip_zero]
      exact congrArg Subtype.val (hg v)
  · intro z
    change H (1,z)∈O
    by_cases hz : (z:ℂ)∈K
    · simpa [H,hz] using hKO hz
    · dsimp [H]
      rw [dif_neg hz]
      exact hδO _ (strictCompressStrip_mem ha hκ hκ₁ (g ⟨z,z.2,hz⟩).2 1)
        (by
          have hB:=strictCompressStrip_one_upper ha hκ hκ₁ (g ⟨z,z.2,hz⟩).2
          have hE:κ*h=a:=div_mul_cancel₀ _ A.pos.ne'
          rw [hE] at hB
          linarith)
  · intro t x y heq
    change HH (t,x)=HH (t,y) at heq
    by_cases hx:(x:ℂ)∈K
    · have hHx:HH (t,x)=x:=Subtype.ext (hHfixed _ _ (hKW' hx))
      by_cases hy:(y:ℂ)∈K
      · have hHy:HH (t,y)=y:=Subtype.ext (hHfixed t y (hKW' hy))
        rwa [hHx,hHy] at heq
      · have he:(HH (t,y):ℂ)∈K:=by rw [←heq,hHx];exact hx
        change H (t,y)∈K at he
        dsimp [H] at he
        rw [dif_neg hy] at he
        exact ((hFm t ⟨y,y.2,hy⟩).2 he).elim
    · by_cases hy:(y:ℂ)∈K
      · have hHy:HH (t,y)=y:=Subtype.ext (hHfixed _ _ (hKW' hy))
        have he:(HH (t,x):ℂ)∈K:=by rw [heq,hHy];exact hy
        change H (t,x)∈K at he
        dsimp [H] at he
        rw [dif_neg hx] at he
        exact ((hFm t ⟨x,x.2,hx⟩).2 he).elim
      · let vx:V:=⟨x,x.2,hx⟩
        let vy:V:=⟨y,y.2,hy⟩
        let z:=g vx
        let w:=g vy
        have he:R (strictCompressStrip a κ t z)=R (strictCompressStrip a κ t w):=by
          have hh:=congrArg Subtype.val heq
          change H (t,x)=H (t,y) at hh
          dsimp [H] at hh
          rw [dif_neg hx,dif_neg hy] at hh
          exact hh
        obtain ⟨n,hn⟩:=hFib _ (strictCompressStrip_mem ha hκ hκ₁ z.2 t) _
          (strictCompressStrip_mem ha hκ hκ₁ w.2 t) he
        have hre:=congrArg Complex.re hn
        have him:=congrArg Complex.im hn
        simp [strictCompressStrip] at hre him
        have hre':(w:ℂ).re=(z:ℂ).re:=(strictCompressRad_strict hκ hκ₁ t).injective hre
        have he':(w:ℂ)=(z:ℂ)+(n:ℂ)*Complex.I:=by
          apply Complex.ext
          · simpa using hre'
          · simpa using him
        apply Subtype.ext
        have hpX:R z=x:=congrArg Subtype.val (hg vx)
        have hpY:R w=y:=congrArg Subtype.val (hg vy)
        rw [←hpX,←hpY,he',strip_period_int A.period z.2 n]
  · intro t z hz
    change H (t,z)∉K
    dsimp [H]
    rw [dif_neg hz]
    exact (hFm t ⟨z,z.2,hz⟩).2

end GeneralMultibrot.CanonicalFullContinuum
