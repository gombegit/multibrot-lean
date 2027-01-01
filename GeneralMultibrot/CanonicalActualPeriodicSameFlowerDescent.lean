/-
Private general-degree Multibrot. No-interior-contact AL6.3 branch:
an actual fine same-flower class joining two periodic old contacts,
whose real lower interval lies in a true common low rectangle
avoiding the coarse bounding ray, descends to the same actual
coarse real marked interval (single side or union of adjacent
sides). Pin the actual coarse original starting mark then compare
the whole original final tail via the exact positive-time identity,
forcing its terminal coordinate onto the SAME lower ideal line.
This is a genuine no-extra-turn assertion, not circular-label only.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixExactTail

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 2200000

/-- Actual affine terminal subpath retains the ordinary left-limit
phase of the original completed physical gap. -/
lemma actual_terminal_subpath_phase {θ : ℂ→ℂ} {p q u : ℂ}
    (γ : Path p q) {t : I} (ht : t<1) {w : ℂ}
    (hPhase : Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 w))
    (he : u=γ t) :
    Tendsto (θ∘(((γ.subpath t 1).cast he γ.target.symm : Path u q).extend)) (𝓝[<] (1:ℝ)) (𝓝 w) := by
  let a : ℝ→ℝ := fun s=> (t:ℝ)+(1-(t:ℝ))*s
  have ac : Continuous a := by dsimp [a];fun_prop
  have aR : Tendsto a (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ha : a 1=1 := by dsimp [a];ring
      have h := (ac.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      rwa [ha] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change (t:ℝ)+(1-(t:ℝ))*s<1
      have ht' : (t:ℝ)<1 := ht
      have hm : (1-(t:ℝ))*s<(1-(t:ℝ))*1 := mul_lt_mul_of_pos_left (show s<1 from hs) (sub_pos.mpr ht')
      rw [mul_one] at hm
      linarith
  refine (hPhase.comp aR).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
  have ha : a s∈Icc (0:ℝ) 1 := by
    dsimp [a]
    have h0 : 0≤(t:ℝ) := t.2.1
    have h1 : (t:ℝ)≤1 := t.2.2
    exact ⟨add_nonneg h0 (mul_nonneg (sub_nonneg.mpr h1) hs.1.le),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr h1) hs.2.le]⟩
  change θ (γ.extend (a s))=θ (((γ.subpath t 1).cast he γ.target.symm).extend s)
  rw [Path.extend_apply _ ha,Path.extend_apply _ ⟨hs.1.le,hs.2.le⟩]
  apply congrArg θ
  change γ ⟨a s,ha⟩=γ (Icc.convexComb t 1 ⟨s,⟨hs.1.le,hs.2.le⟩⟩)
  apply congrArg γ
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (t:ℝ)+(1-(t:ℝ))*s=(1-s)*(t:ℝ)+s*1
  ring

/-- If an actual fine flower-trivial gap joins two periodic
contacts and its complete real lower side pair is physically in a
verified small common low rectangle that excludes the one coarse
bounding ray, then its original lifted coarse path is flower-trivial
and ends in the same exact selected combined coarse interval as its
original starting mark. When that interval contains two adjacent
sides, the actual distinct terminal physical phase identifies which
of the two. -/
theorem actual_periodic_same_flower_descends {K O Y Z : Set ℂ} {φ θ P Q : ℂ→ℂ}
    {h k e : ℝ} {N : Filter ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKn : K.Nonempty)
    (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hKO : K⊆O)
    (hYK : Y⊆Kᶜ) (hOY : O\K⊆Y) (hZY : Z⊆Y)
    (B : UniversalEnd Y (𝓝ˢ K) θ Q k) (R' : ReflectedOrdinaryEnd θ Q k)
    (F : AF Z N P h)
    {r : ℝ→ℂ} (hrc : Continuous r) (hr0 : r 0∈K) (hr1 : r 1∈frontier O)
    (hrm : MapsTo r (Ioo 0 1) (O\K)) (hrI : InjOn r (Ioo 0 1))
    {a b x : ℝ} (hab : a<b) (hb1 : b<a+1) (hx : x∈Ioo a b)
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase a)))
    {J L J' L' : Set ℝ} (αF : ProperIdealPath h 0 0 J L)
    (δ : ProperIdealPath k 0 e J' L') (hδ0 : δ.path 0=(x:ℂ))
    {p q : ℂ} (old : Path p q)
    (hOldFine : ∀ t∈Ioo (0:I) 1,old t=P (αF.path t))
    (hOldCoarse : ∀ t∈Ioo (0:I) 1,Q (δ.path t)=old t)
    {qPhase : ℂ} (hq : qPhase∈R'.axisPhase '' Ioo a b)
    (hqL : Tendsto (θ∘old.extend) (𝓝[<] (1:ℝ)) (𝓝 qPhase))
    {l u τ : ℝ} (hτ : 0<τ)
    (hα0 : (αF.path 0).re∈Ioo l u) (hα1 : (αF.path 1).re∈Ioo l u)
    (hLow : ∀ z∈S h,z∈lowRect l u τ→P z∈(O\K)\(r '' Icc 0 1)) :
    e=0∧(δ.path 1).re∈Ioo a b∧R'.axisPhase (δ.path 1).re=qPhase := by
  obtain ⟨V,j,U,hFib,⟨R₀⟩⟩ := actual_one_hole_universal_end E hK hKn hO hOs hOb hKO
  let αrev : ProperIdealPath h 0 0 L J :=
    ⟨⟨αF.path∘unitInterval.symm,αF.path.continuous.comp unitInterval.continuous_symm⟩,
      fun t ht=>αF.interior (unitInterval.symm t) (by
        change 0<1-(t:ℝ)∧1-(t:ℝ)<1
        exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩),
      by simpa using αF.finish,by simpa using αF.start⟩
  obtain ⟨s₀,hs₀,hPre⟩ := actual_truncate_lower_path_low_rect αF hτ hα0
  obtain ⟨t₀,ht₀,hPost⟩ := actual_truncate_lower_path_low_rect αrev hτ (by simpa [αrev] using hα1)
  let s : I := ⟨(s₀:ℝ)/2,(div_pos hs₀.1 (by norm_num)).le,by linarith [show (s₀:ℝ)<1 from hs₀.2]⟩
  let t' : I := ⟨(t₀:ℝ)/2,(div_pos ht₀.1 (by norm_num)).le,by linarith [show (t₀:ℝ)<1 from ht₀.2]⟩
  let t := unitInterval.symm t'
  have hsi : s∈Ioo (0:I) 1 := ⟨div_pos hs₀.1 (by norm_num),by change (s₀:ℝ)/2<1;linarith [show (s₀:ℝ)<1 from hs₀.2]⟩
  have ht'i : t'∈Ioo (0:I) 1 := ⟨div_pos ht₀.1 (by norm_num),by change (t₀:ℝ)/2<1;linarith [show (t₀:ℝ)<1 from ht₀.2]⟩
  have hti : t∈Ioo (0:I) 1 := by change 0<1-(t':ℝ)∧1-(t':ℝ)<1;exact ⟨sub_pos.mpr ht'i.2,sub_lt_self _ ht'i.1⟩
  have hst : s<t := by change (s₀:ℝ)/2<1-(t₀:ℝ)/2;linarith [show (s₀:ℝ)<1 from hs₀.2,show (t₀:ℝ)<1 from ht₀.2]
  have hsLe : s≤s₀ := by change (s₀:ℝ)/2≤s₀;linarith [show 0<(s₀:ℝ) from hs₀.1]
  have htLe : t'≤t₀ := by change (t₀:ℝ)/2≤t₀;linarith [show 0<(t₀:ℝ) from ht₀.1]
  have hsL : αF.path s∈lowRect l u τ := hPre s ⟨hsi.1,hsLe⟩
  have htL : αF.path t∈lowRect l u τ := hPost t' ⟨ht'i.1,htLe⟩
  let z : S h := ⟨αF.path s,αF.interior s hsi⟩
  let w : S h := ⟨αF.path t,αF.interior t hti⟩
  let D : Set ℂ := (O\K)\(r '' Icc 0 1)
  obtain ⟨μ,hμ⟩ := actual_fine_low_rectangle_join F (x:=z) (y:=w) hsL htL hLow
  let δP := actualProperPath δ
  let zc : S k := ⟨δ.path s,δ.interior s hsi⟩
  let α : Path p (P z) := (old.subpath 0 s).cast ((old.source).symm) ((hOldFine s hsi).symm)
  let αLift : Path (x:ℂ) (zc:ℂ) := (δP.subpath 0 s).cast hδ0.symm rfl
  let ρ : Path (P w) q := (old.subpath t 1).cast ((hOldFine t hti).symm) old.target.symm
  have hαtime (v : I) (hv : 0<v) : Icc.convexComb (0:I) s v∈Ioc (0:I) s₀ :=
    ⟨by change 0<((Icc.convexComb (0:I) s v:I):ℝ);rw [Icc.coe_convexComb,show ((0:I):ℝ)=0 from rfl,mul_zero,zero_add];exact mul_pos hv hsi.1,
      (Icc.convexComb_le s.2.1 v).trans hsLe⟩
  have hαtime' (v : I) (hv : 0<v) : Icc.convexComb (0:I) s v∈Ioo (0:I) 1 :=
    ⟨(hαtime v hv).1,(hαtime v hv).2.trans_lt hs₀.2⟩
  have hα (v : I) (hv : 0<v) : α v∈D := by
    change old (Icc.convexComb (0:I) s v)∈D
    rw [hOldFine _ (hαtime' v hv)]
    exact hLow _ (αF.interior _ (hαtime' v hv)) (hPre _ (hαtime v hv))
  have hαm (v : I) (hv : 0<v) : αLift v∈S k := δ.interior _ (hαtime' v hv)
  have hαEq (v : I) (hv : 0<v) : Q (αLift v)=α v := hOldCoarse _ (hαtime' v hv)
  have hρtime (v : I) (hv : v<1) : Icc.convexComb t (1:I) v∈Ioo (0:I) 1 :=
    ⟨hti.1.trans_le (Icc.le_convexComb t.2.2 v),by
      change ((Icc.convexComb t (1:I) v:I):ℝ)<1
      rw [Icc.coe_convexComb,show ((1:I):ℝ)=1 from rfl,mul_one]
      nlinarith [mul_pos (sub_pos.mpr (show (v:ℝ)<1 from hv)) (sub_pos.mpr (show (t:ℝ)<1 from hti.2))]⟩
  have hρ (v : I) (hv : v<1) : ρ v∈D := by
    let v' := Icc.convexComb t (1:I) v
    have hv' : v'∈Ioo (0:I) 1 := hρtime v hv
    change old v'∈D
    rw [hOldFine _ hv']
    have hLe : unitInterval.symm v'≤t' := by
      change 1-(v':ℝ)≤(t':ℝ)
      have hh : t≤v' := Icc.le_convexComb t.2.2 v
      change (t:ℝ)≤(v':ℝ) at hh
      change 1-(t':ℝ)≤(v':ℝ) at hh
      linarith
    have he : unitInterval.symm v'∈Ioc (0:I) t₀ := ⟨sub_pos.mpr hv'.2,hLe.trans htLe⟩
    have hh := hPost (unitInterval.symm v') he
    change αF.path (unitInterval.symm (unitInterval.symm v'))∈lowRect l u τ at hh
    rw [unitInterval.symm_symm] at hh
    exact hLow _ (αF.interior _ hv') hh
  have hαL : Tendsto αLift.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using ((αLift.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
      rw [Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩]
      exact hαm _ hv.1
  have hαPhase : Tendsto (θ∘α.extend) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase x)) := by
    refine ((actual_reflected_general_phase R' x).comp hαL).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
    change θ (Q (αLift.extend v))=θ (α.extend v)
    rw [Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩,Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩,hαEq _ hv.1]
  have hρPhase : Tendsto (θ∘ρ.extend) (𝓝[<] (1:ℝ)) (𝓝 qPhase) := by
    have hh := actual_terminal_subpath_phase old hti.2 hqL (u:=P w) (hOldFine t hti).symm
    exact hh
  obtain ⟨V,j,U,hFib,⟨R₀⟩⟩ := actual_one_hole_universal_end E hK hKn hO hOs hOb hKO
  obtain ⟨T,Td,Tm,Te,Tz,y,hy,η,hyq,hη⟩ :=
    actual_AL_avoiding_prefix_deck_exact_tail (D:=D) (D₀:=D)
      E hK hO hKO hYK hOY hZY U B R₀ R' F hFib hrc hr0 hr1 hrm hrI hab hb1 hx hrPhase
      α αLift μ ρ (hD:=sdiff_subset) (hDavoid:=fun z hz v hv he=>hz.2 ⟨v,⟨hv.1.le,hv.2.le⟩,he.symm⟩)
      hα hμ hρ hαm hαEq hq hαPhase hρPhase hρ
  have hEq : ∀ v∈Ioo (0:I) 1,T (αF.path v)=δ.path v :=
    actual_original_hop_lift_eq B.af αF δ.path Td Tm Te
      (fun v hv=>(hOldCoarse v hv).trans (hOldFine v hv)) hsi Tz
  let ξ := (δP.subpath t 1).symm
  have hξm : MapsTo ξ (Ioc (0:I) 1) (S k) := by
    intro v hv
    change δ.path (Icc.convexComb t (1:I) (unitInterval.symm v))∈S k
    exact δ.interior _ (hρtime _ (by change 1-(v:ℝ)<1;linarith [show (0:ℝ)<v from hv.1]))
  have hηm : MapsTo η (Ioc (0:I) 1) (S k) := fun _ hv=>(hη _ hv.1).1
  have hEq' : ∀ v∈Ioc (0:I) 1,Q (η v)=Q (ξ v) := by
    intro v hv
    rw [(hη v hv.1).2.2]
    change old (Icc.convexComb t (1:I) (unitInterval.symm v))=Q (δ.path (Icc.convexComb t (1:I) (unitInterval.symm v)))
    exact (hOldCoarse _ (hρtime _ (by change 1-(v:ℝ)<1;linarith [show (0:ℝ)<v from hv.1]))).symm
  have hPin : η 1=ξ 1 := by
    rw [η.target]
    change T (αF.path t)=δ.path (Icc.convexComb t (1:I) (unitInterval.symm (1:I)))
    rw [show unitInterval.symm (1:I)=0 by simp,Icc.convexComb_zero]
    exact hEq t hti
  have hAll := B.af.uniq isPreconnected_Ioc η.continuous.continuousOn ξ.continuous.continuousOn
    hηm hEq' (show (1:I)∈Ioc (0:I) 1 by constructor <;> norm_num) hPin
  have hClosed : IsClosed {v:I|η v=ξ v} := isClosed_eq η.continuous ξ.continuous
  have h0 : (0:I)∈closure (Ioc (0:I) 1) := by
    rw [closure_Ioc (show (0:I)≠1 by norm_num)]
    exact ⟨le_rfl,by norm_num⟩
  have h0eq := (closure_minimal (show Ioc (0:I) 1⊆{v:I|η v=ξ v} from hAll) hClosed) h0
  have hyEq : δ.path 1=(y:ℂ) := by
    change η 0=ξ 0 at h0eq
    rw [η.source] at h0eq
    change (y:ℂ)=δ.path (Icc.convexComb t (1:I) (unitInterval.symm (0:I))) at h0eq
    rw [show unitInterval.symm (0:I)=1 by simp,Icc.convexComb_one] at h0eq
    exact h0eq.symm
  refine ⟨?_,?_,?_⟩
  · have hh := congrArg Complex.im hyEq
    simpa [δ.finish.2] using hh
  · simpa [hyEq] using hy
  · simpa [hyEq] using hyq

end GeneralMultibrot.CanonicalFullContinuum
