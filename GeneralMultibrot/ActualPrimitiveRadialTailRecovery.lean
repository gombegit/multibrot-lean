/-
Reconstructed after private executor reset, not yet kernel checked.
A genuine annular tail is straightened to a radial tail using its
own varying phase. No branch of logarithm or boundary extension of
the original open path is needed. The moving radial coordinate stays
strictly above the filled center disk and approaches it uniformly.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualPrimitiveRadialTailRecovery
set_option maxHeartbeats 1400000
abbrev J:=Ioo (0:ℝ) 1
abbrev I₀:=unitInterval

variable (l:J)

/-- Leftward capped time and moving evaluation angle. -/
def leftAt (s:I₀) (t:J):J :=
  ⟨(1-(s:ℝ))*min (t:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ),by
    have ht:0<min (t:ℝ) (l:ℝ):=lt_min t.property.1 l.property.1
    have hl:=l.property.2
    have hs:=s.property
    constructor
    · by_cases h:(s:ℝ)=1
      · simpa [h] using l.property.1
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.2 (lt_of_le_of_ne hs.2 h)) ht)
          (mul_nonneg hs.1 l.property.1.le)
    · have hh:=min_le_right (t:ℝ) (l:ℝ)
      nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.2 hs.2),hl]⟩

def capAt(t:J):J := leftAt l 0 t

lemma leftAt_cont : Continuous (fun z:I₀×J=>leftAt l z.1 z.2):=by
  apply Continuous.subtype_mk
  fun_prop

lemma capAt_cont:Continuous (capAt l):=by
  exact (leftAt_cont l).comp (continuous_const.prodMk continuous_id : Continuous (fun t:J=>((0:I₀),t)))

lemma leftAt_le (s:I₀) (t:J):(leftAt l s t:ℝ)≤(l:ℝ):=by
  have hh:=min_le_right (t:ℝ) (l:ℝ)
  change (1-(s:ℝ))*min (t:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ)≤(l:ℝ)
  nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.2 s.property.2)]

lemma capAt_eq {t:J}(ht:(t:ℝ)≤(l:ℝ)):capAt l t=t:=by
  apply Subtype.ext
  simp [capAt,leftAt,min_eq_left ht]

lemma leftAt_zero {t:J}(ht:(t:ℝ)≤(l:ℝ)):leftAt l 0 t=t:=capAt_eq l ht

lemma leftAt_one (t:J):leftAt l 1 t=l:=by
  apply Subtype.ext
  simp [leftAt]

lemma leftAt_cut (s:I₀):leftAt l s l=l:=by
  apply Subtype.ext
  change (1-(s:ℝ))*min (l:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ)=(l:ℝ)
  rw [min_self]
  ring

variable (q:J→ℂ) (ρ:ℝ)

/-- Interpolated genuine radius of the old path, with the cutoff
point fixed at every homotopy time. -/
def tailRadius (s:I₀) (t:J):ℝ:=
  (1-(s:ℝ))*‖q (capAt l t)‖+
    (s:ℝ)*(1+(ρ-1)*((capAt l t:ℝ)/(l:ℝ)))

def phasePart (z:ℂ):ℂ:=(‖z‖:ℂ)⁻¹*z

def radialTail (s:I₀) (t:J):ℂ:=
  (tailRadius l q ρ s t:ℂ)*phasePart (q (leftAt l s t))

lemma norm_phasePart {z:ℂ}(hz:z≠0):‖phasePart z‖=1:=by
  have h:=norm_ne_zero_iff.2 hz
  simp [phasePart,Complex.norm_real,abs_of_nonneg (norm_nonneg _),h]

lemma radialTail_norm {s:I₀}{t:J}
    (hq:q (leftAt l s t)≠0)(hr:0≤tailRadius l q ρ s t):
    ‖radialTail l q ρ s t‖=tailRadius l q ρ s t:=by
  simp [radialTail,norm_mul,norm_phasePart hq,Complex.norm_real,abs_of_nonneg hr]

lemma radialTail_cont (hq:Continuous q)(hn:∀t:J,(t:ℝ)≤(l:ℝ)→q t≠0):
    Continuous (fun z:I₀×J=>radialTail l q ρ z.1 z.2):=by
  have hc:=hq.comp ((capAt_cont l).comp continuous_snd : Continuous (fun z:I₀×J=>capAt l z.2))
  have hφ:=hq.comp (leftAt_cont l)
  have hNorm:=hφ.norm
  have hNormC:Continuous (fun z:I₀×J=>(‖q (leftAt l z.1 z.2)‖:ℂ)):=Complex.continuous_ofReal.comp hNorm
  have hInv:Continuous (fun z:I₀×J=>(‖q (leftAt l z.1 z.2)‖:ℂ)⁻¹):=
    hNormC.inv₀ (fun z=>by exact_mod_cast norm_ne_zero_iff.2 (hn _ (leftAt_le l _ _)))
  have hTime:=((capAt_cont l).comp continuous_snd : Continuous (fun z:I₀×J=>capAt l z.2))
  have hReal:=continuous_subtype_val.comp hTime
  have hs:Continuous (fun z:I₀×J=>(z.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hR:Continuous (fun z:I₀×J=>tailRadius l q ρ z.1 z.2):=by
    unfold tailRadius
    exact ((continuous_const.sub hs).mul hc.norm).add (hs.mul (continuous_const.add (continuous_const.mul (hReal.div_const _))))
  exact (Complex.continuous_ofReal.comp hR).mul (hInv.mul hφ)

lemma radialTail_zero {t:J}(ht:(t:ℝ)≤(l:ℝ))(hq:q t≠0):
    radialTail l q ρ 0 t=q t:=by
  have hn:‖q t‖≠0:=norm_ne_zero_iff.2 hq
  have hnC:(‖q t‖:ℂ)≠0:=by exact_mod_cast hn
  simp [radialTail,tailRadius,phasePart,capAt_eq l ht,leftAt_zero l ht,mul_assoc,hnC]

lemma radialTail_cut (s:I₀)(hρ:‖q l‖=ρ)(hr:0<ρ):
    radialTail l q ρ s l=q l:=by
  have hnC:(ρ:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hl:(l:ℝ)≠0:=l.property.1.ne'
  have hR:tailRadius l q ρ s l=ρ:=by
    unfold tailRadius
    rw [capAt_eq l le_rfl,hρ,div_self hl]
    ring
  simp [radialTail,hR,phasePart,leftAt_cut l,hρ,mul_assoc,hnC]

lemma radialTail_one (t:J)(ht:(t:ℝ)≤(l:ℝ)):
    radialTail l q ρ 1 t=
      ((1+(ρ-1)*((t:ℝ)/(l:ℝ)):ℝ):ℂ)*phasePart (q l):=by
  simp [radialTail,tailRadius,leftAt_one,capAt_eq l ht]

/-- The interpolation stays in the actual open annulus, and does not
overshoot the common broad collar radius even if the original
left tail crosses the smaller cutoff circle earlier. -/
lemma radialTail_bounds (hρ:1<ρ) {R:ℝ}(hρR:ρ≤R) {s:I₀}{t:J}(ht:(t:ℝ)≤(l:ℝ))
    (hq:1<‖q t‖)(hR:‖q t‖≤R)(hn:∀u:J,(u:ℝ)≤(l:ℝ)→q u≠0):
    1<‖radialTail l q ρ s t‖ ∧ ‖radialTail l q ρ s t‖≤R:=by
  have hl:=l.property.1
  have hFrac:0<(t:ℝ)/(l:ℝ)∧(t:ℝ)/(l:ℝ)≤1:=
    ⟨div_pos t.property.1 hl,(div_le_one hl).2 ht⟩
  have hLin:1<1+(ρ-1)*((t:ℝ)/(l:ℝ)):=lt_add_of_pos_right _ (mul_pos (sub_pos.2 hρ) hFrac.1)
  have hLin2:1+(ρ-1)*((t:ℝ)/(l:ℝ))≤ρ:=by
    nlinarith only [mul_le_mul_of_nonneg_left hFrac.2 (sub_nonneg.2 hρ.le)]
  have he:tailRadius l q ρ s t=(1-(s:ℝ))*‖q t‖+(s:ℝ)*(1+(ρ-1)*((t:ℝ)/(l:ℝ))):=by
    simp [tailRadius,capAt_eq l ht]
  have hPos:1<tailRadius l q ρ s t:=by
    rw [he]
    by_cases hs:(s:ℝ)=1
    · simpa [hs] using hLin
    · nlinarith only [mul_lt_mul_of_pos_left hq (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
        mul_le_mul_of_nonneg_left hLin.le s.property.1]
  rw [radialTail_norm l q ρ (hn _ (leftAt_le l _ _)) (by linarith)]
  refine ⟨hPos,?_⟩
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hR (sub_nonneg.2 s.property.2),
    mul_le_mul_of_nonneg_left (hLin2.trans hρR) s.property.1]

/-- Uniform quantitative approach to the missing inner unit circle,
retained for all homotopy times. This is what yields actual properness
after joining the unchanged middle and symmetric other tail. -/
lemma radialTail_uniform {ε:ℝ}(hε:0<ε)(hρ:1<ρ)
    (hn:∀u:J,(u:ℝ)≤(l:ℝ)→1<‖q u‖)
    (hNear:∃δ>0,∀u:J,(u:ℝ)<δ→‖q u‖<1+ε):
    ∃δ>0,∀s:I₀,∀t:J,(t:ℝ)<δ→
      1<‖radialTail l q ρ s t‖∧‖radialTail l q ρ s t‖<1+ε:=by
  obtain ⟨δ,hδ,hD⟩:=hNear
  let e:=min δ (min (l:ℝ) (ε*(l:ℝ)/(ρ-1)))
  have he:0<e:=lt_min hδ (lt_min l.property.1 (div_pos (mul_pos hε l.property.1) (sub_pos.2 hρ)))
  refine ⟨e,he,?_⟩
  intro s t ht
  have htl:(t:ℝ)≤(l:ℝ):=ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq:=hn t htl
  have hq':‖q t‖<1+ε:=hD t (ht.trans_le (min_le_left _ _))
  have hp:1+(ρ-1)*((t:ℝ)/(l:ℝ))<1+ε:=by
    have h: (t:ℝ)<ε*(l:ℝ)/(ρ-1):=ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h':(t:ℝ)*(ρ-1)<ε*(l:ℝ):=(lt_div_iff₀ (sub_pos.2 hρ)).1 h
    have h'':(ρ-1)*((t:ℝ)/(l:ℝ))<ε:=by
      rw [←mul_div_assoc,div_lt_iff₀ l.property.1]
      linarith [h']
    linarith
  have he':tailRadius l q ρ s t=(1-(s:ℝ))*‖q t‖+(s:ℝ)*(1+(ρ-1)*((t:ℝ)/(l:ℝ))):=by
    simp [tailRadius,capAt_eq l htl]
  have hnq:q (leftAt l s t)≠0:=fun h=>by
    have hN:=hn (leftAt l s t) (leftAt_le l s t)
    rw [h,norm_zero] at hN
    norm_num at hN
  have hPos:1<tailRadius l q ρ s t:=by
    rw [he']
    have hB:1<1+(ρ-1)*((t:ℝ)/(l:ℝ)):=lt_add_of_pos_right _ (mul_pos (sub_pos.2 hρ) (div_pos t.property.1 l.property.1))
    by_cases hs:(s:ℝ)=1
    · simpa [hs] using hB
    · nlinarith only [mul_lt_mul_of_pos_left hq (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
        mul_le_mul_of_nonneg_left hB.le s.property.1]
  rw [radialTail_norm l q ρ hnq (by linarith)]
  refine ⟨hPos,?_⟩
  rw [he']
  by_cases hs:(s:ℝ)=1
  · simpa [hs] using hp
  · nlinarith only [mul_lt_mul_of_pos_left hq' (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
      mul_le_mul_of_nonneg_left hp.le s.property.1]

/-- Last genuine radial crossing before the original compact middle.
This does not assume monotonicity of the old path or the uniqueness of
its intersection with the cutoff circle. -/
theorem last_cutoff (f:J→ℝ)(hf:Continuous f)(a:J)(R:ℝ)
    (hA:R<f a)(hLow:∃ε>0,∀t:J,(t:ℝ)<ε→f t<R):
    ∃l:J,(l:ℝ)<a∧f l=R∧∀t:J,(l:ℝ)<t→(t:ℝ)≤a→R<f t:=by
  obtain ⟨ε,hε,hNear⟩:=hLow
  let δ:=min ε (a:ℝ)/2
  have hδ:0<δ:=half_pos (lt_min hε a.property.1)
  have hδa:δ<(a:ℝ):=by dsimp [δ];linarith [min_le_right ε (a:ℝ),a.property.1]
  have hδε:δ<ε:=by dsimp [δ];linarith [min_le_left ε (a:ℝ)]
  let jδ:J:=⟨δ,hδ,hδa.trans a.property.2⟩
  let ct:ℝ→J:=fun x=>⟨projIcc δ (a:ℝ) hδa.le x,
    hδ.trans_le (projIcc δ (a:ℝ) hδa.le x).property.1,
    (projIcc δ (a:ℝ) hδa.le x).property.2.trans_lt a.property.2⟩
  have hct:Continuous ct:=by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_projIcc
  have hctEq {x:ℝ}(hx:x∈Icc δ (a:ℝ)):(ct x:ℝ)=x:=congrArg Subtype.val (projIcc_of_mem hδa.le hx)
  have hctδ:ct δ=jδ:=Subtype.ext (hctEq ⟨le_rfl,hδa.le⟩)
  have hctA:ct a=a:=Subtype.ext (hctEq ⟨hδa.le,le_rfl⟩)
  let g:ℝ→ℝ:=f∘ct
  have hg:Continuous g:=hf.comp hct
  have hga:R<g a:=by dsimp [g];rwa [hctA]
  have hgδ:g δ<R:=by dsimp [g];rw [hctδ];exact hNear jδ hδε
  let S:=Icc δ (a:ℝ)∩g⁻¹' {R}
  have hSc:IsCompact S:=isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have hSn:S.Nonempty:=by
    obtain ⟨l,hl,hl'⟩:=intermediate_value_Icc hδa.le hg.continuousOn
      (show R∈Icc (g δ) (g a) from ⟨hgδ.le,hga.le⟩)
    exact ⟨l,hl,hl'⟩
  obtain ⟨x,hx,hmax⟩:=hSc.exists_isMaxOn hSn continuous_id.continuousOn
  let l:J:=ct x
  have hxl:(l:ℝ)=x:=hctEq hx.1
  have hfx:f l=R:=hx.2
  have hxa:x<(a:ℝ):=lt_of_le_of_ne hx.1.2 (fun he=>hga.ne' (he ▸ hx.2))
  refine ⟨l,hxl.trans_lt hxa,hfx,?_⟩
  intro t ht hta
  have hxt:x<(t:ℝ):=by rwa [←hxl]
  let yt:ℝ:=(t:ℝ)
  have hy:Icc yt (a:ℝ)⊆Icc δ (a:ℝ):=fun _ h=>⟨hx.1.1.trans (hxt.le.trans h.1),h.2⟩
  have hytEq:ct yt=t:=Subtype.ext (hctEq ⟨hx.1.1.trans hxt.le,hta⟩)
  by_contra! hn
  have hgn:g yt≤R:=by dsimp [g];rwa [hytEq]
  obtain ⟨s,hs,hgS⟩:=intermediate_value_Icc hta hg.continuousOn
    (show R∈Icc (g yt) (g a) from ⟨hgn,hga.le⟩)
  have hsS:s∈S:=⟨hy hs,hgS⟩
  exact (hxt.trans_le hs.1).not_ge (hmax hsS)

end GeneralMultibrot.ActualPrimitiveRadialTailRecovery
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_cont
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_zero
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_cut
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_one
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_bounds
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.radialTail_uniform
#print axioms GeneralMultibrot.ActualPrimitiveRadialTailRecovery.last_cutoff
