/- Recovery reconstruction: true proper class equality of two
literal lifted segments gives the exact relative closed arc class.
All tiny ends are physical ring bands and all homotopies are
inside the actual outer-trim support. -/
module
public import GeneralMultibrot.ActualALSewnActualTinyPoint
public import GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
public import GeneralMultibrot.ActualPrimitiveClosedFromProper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperRim GeneralMultibrot.ActualALSewnOuterArch
open GeneralMultibrot.ActualALUpperProperSegments GeneralMultibrot.ActualALSewnTinyRingTails
open GeneralMultibrot.PrimitiveRingCompression GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveClosedFromProper (closed_near_start closed_near_end)
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths (toClosed)
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnClosedFromProper
set_option maxHeartbeats 700000
variable {d t₀ e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t₀]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→target R)(hG:IsCoveringMap G)
variable (hFin:∀x:target R,(G⁻¹'{x}).Finite)
variable [Finite (Isl Q G)]
variable (W₀:Set S)(hLargeW:∀I:Isl Q G,I.2.val⊆W₀)
theorem low_band_support (I:AllRing Q G):lowBand Q G hG hFin I⊆support (rings Q G hG hFin I):=by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(Int.fract z.1,z.2),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,⟨hz.2.1.le,by linarith [hz.2.2]⟩⟩,?_⟩
  have he:z.1=Int.fract z.1+(↑(⌊z.1⌋):ℝ):=(Int.fract_add_floor _).symm
  change _ = (rings Q G hG hFin I).E (z.1,z.2)
  conv_rhs=>rw [he]
  exact (per_int _ _ _ ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩ _).symm

theorem support_boundary_circle (I:AllRing Q G){x:S}(hx:x∈support (rings Q G hG hFin I))
    (hxV:x∈(archOn Q G hG W₀).S ∅)(hxW:x∉thinOn Q G W₀):
    x∈range (rings Q G hG hFin I).c:=by
  obtain ⟨z,hz,rfl⟩:=hx
  by_cases hr:z.2=0
  · exact ⟨z.1,by change (rings Q G hG hFin I).E (z.1,0)=_;rw [←hr]⟩
  · exfalso
    apply hxW
    rw [actual_thin_on_closed_minus_rings Q G hG hFin W₀]
    refine ⟨hxV,?_⟩
    intro h
    obtain ⟨J,a,he⟩:=mem_iUnion.1 h
    by_cases hIJ:I=J
    · subst J
      have he':(rings Q G hG hFin I).E z=(rings Q G hG hFin I).E (a,0):=he.symm
      exact hr (((rings Q G hG hFin I).inj z.1 a z.2
        ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩ 0 (by norm_num) he').1)
    · have hA:(rings Q G hG hFin I).E z∈band (rings Q G hG hFin I):=⟨z,⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩,rfl⟩
      have hB:(rings Q G hG hFin I).E z∈band (rings Q G hG hFin J):=⟨(a,0),⟨trivial,by norm_num⟩,he⟩
      exact disjoint_left.1 (actual_bands_disjoint Q G hG hFin hIJ) hA hB

theorem endpoint_support_start (I:AllRing Q G){α:unitInterval→S}(hα:Continuous α)
    (hL:∃r>0,∀u:J,(u:ℝ)<r→α (toClosed u)∈lowBand Q G hG hFin I):
    α 0∈support (rings Q G hG hFin I):=by
  by_contra h
  obtain ⟨r,hr,hR⟩:=closed_near_start hα (support_closed _).isOpen_compl h
  obtain ⟨v,hv,hV⟩:=hL
  let u:J:=⟨min 1 (min r v)/2,half_pos (lt_min one_pos (lt_min hr hv)),by linarith [min_le_left (1:ℝ) (min r v)]⟩
  have hu:(u:ℝ)<r:=by change min 1 (min r v)/2<r;linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_left r v)]
  have hu':(u:ℝ)<v:=by change min 1 (min r v)/2<v;linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_right r v)]
  exact hR (toClosed u) hu (low_band_support Q G hG hFin I (hV u hu'))

theorem endpoint_support_end (I:AllRing Q G){α:unitInterval→S}(hα:Continuous α)
    (hL:∃r>0,∀u:J,1-r<(u:ℝ)→α (toClosed u)∈lowBand Q G hG hFin I):
    α 1∈support (rings Q G hG hFin I):=by
  by_contra h
  obtain ⟨r,hr,hR⟩:=closed_near_end hα (support_closed _).isOpen_compl h
  obtain ⟨v,hv,hV⟩:=hL
  let e:=min 1 (min r v)/2
  have hE:0<e:=half_pos (lt_min one_pos (lt_min hr hv))
  have hE1:e<1:=by dsimp [e];linarith [min_le_left (1:ℝ) (min r v)]
  let u:J:=⟨1-e,sub_pos.2 hE1,sub_lt_self _ hE⟩
  have hu:1-r<(u:ℝ):=by change 1-r<1-e;dsimp [e];linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_left r v)]
  have hu':1-v<(u:ℝ):=by change 1-v<1-e;dsimp [e];linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_right r v)]
  exact hR (toClosed u) hu (low_band_support Q G hG hFin I (hV u hu'))

def doubleCompress (I J:AllRing Q G)(z:unitInterval×S):S:=
  compress (rings Q G hG hFin J) z.1 (compress (rings Q G hG hFin I) z.1 z.2)
theorem double_cont (I J:AllRing Q G):Continuous (doubleCompress Q G hG hFin I J):=
  (compress_continuous _).comp (continuous_fst.prodMk (compress_continuous _))
theorem double_zero (I J:AllRing Q G)(x:S):doubleCompress Q G hG hFin I J (0,x)=x:=by simp [doubleCompress,compress_zero]
include hLargeW in
theorem double_preserves_V (I J:AllRing Q G)(s:unitInterval)(x:S)(hx:x∈(archOn Q G hG W₀).S ∅):
    doubleCompress Q G hG hFin I J (s,x)∈(archOn Q G hG W₀).S ∅:=
  compress_preserves_side _ (actual_ring_below_outer Q G hG hFin W₀ hLargeW J.1 J.2 ∅ (by simp)) s
    (compress_preserves_side _ (actual_ring_below_outer Q G hG hFin W₀ hLargeW I.1 I.2 ∅ (by simp)) s hx)

theorem compress_other_circle (I J:AllRing Q G)(s:unitInterval){x:S}(hx:x∈range (rings Q G hG hFin J).c):
    compress (rings Q G hG hFin I) s x=x:=by
  by_cases he:I=J
  · subst I;exact compress_circle_fixed _ s hx
  · have hb:x∈band (rings Q G hG hFin J):=by obtain ⟨a,rfl⟩:=hx;exact ⟨(a,0),⟨trivial,by norm_num⟩,rfl⟩
    exact compress_off_support _ _ _ (fun h=>disjoint_left.1 (actual_bands_disjoint Q G hG hFin he) (support_sub _ h) hb)

theorem double_fixes_circle (I J L:AllRing Q G)(s:unitInterval){x:S}(hx:x∈range (rings Q G hG hFin L).c):
    doubleCompress Q G hG hFin I J (s,x)=x:=by
  unfold doubleCompress
  rw [compress_other_circle Q G hG hFin I L s hx,compress_other_circle Q G hG hFin J L s hx]

theorem double_low_left (I J:AllRing Q G){x:S}(hx:x∈lowBand Q G hG hFin I):
    doubleCompress Q G hG hFin I J (1,x)∈range (rings Q G hG hFin I).c:=by
  obtain ⟨⟨a,r⟩,hr,rfl⟩:=hx
  have h:=compress_low_to_circle (rings Q G hG hFin I) a r hr.2.1.le hr.2.2.le
  unfold doubleCompress
  rw [compress_other_circle Q G hG hFin J I _ h]
  exact h

theorem double_low_right (I J:AllRing Q G){x:S}(hx:x∈lowBand Q G hG hFin J):
    doubleCompress Q G hG hFin I J (1,x)∈range (rings Q G hG hFin J).c:=by
  by_cases he:I=J
  · subst I;exact double_low_left Q G hG hFin J J hx
  · have hb:x∈band (rings Q G hG hFin J):=low_band_sub Q G hG hFin J hx
    unfold doubleCompress
    rw [compress_off_support _ _ _ (fun h=>disjoint_left.1 (actual_bands_disjoint Q G hG hFin he) (support_sub _ h) hb)]
    obtain ⟨⟨a,r⟩,hr,rfl⟩:=hx
    exact compress_low_to_circle _ a r hr.2.1.le hr.2.2.le
section Genuine
variable {X:Set S}(hX:X⊆thinOn Q G W₀)
variable (EE Et:MarkedEnds X (Isl Q G))
variable (hNested:∀i,Et.near i⊆EE.near i)
variable (hTiny:∀I:Isl Q G,∀x:X,x∈Et.near (some I)→∃j:AllRing Q G,x.val∈lowBand Q G hG hFin j)
variable {α β:unitInterval→S}
variable (hα:Continuous α)(hβ:Continuous β)
variable (hαV:∀t,α t∈(archOn Q G hG W₀).S ∅)(hβV:∀t,β t∈(archOn Q G hG W₀).S ∅)
variable (hαW:∀t:J,α (toClosed t)∈X)(hβW:∀t:J,β (toClosed t)∈X)
variable (I₀ I₁:Isl Q G)
variable (hα0:α 0∈fineClosed Q G I₀)(hα1:α 1∈fineClosed Q G I₁)
variable (hβ0:β 0∉thinOn Q G W₀)(hβ1:β 1∉thinOn Q G W₀)
variable (hBig0:∃r>0,∀t:J,(t:ℝ)<r→(⟨α (toClosed t),hαW t⟩:X)∈EE.near (some I₀))
variable (hBig1:∃r>0,∀t:J,1-r<(t:ℝ)→(⟨α (toClosed t),hαW t⟩:X)∈EE.near (some I₁))

include hLargeW hX hNested hTiny hα hβ hαV hβV hα0 hα1 hβ0 hβ1 hBig0 hBig1 in
/-- Exact genuine relative closed class of two actual lifted
terminal intervals having the same true proper class.  Both
relative endpoint marks are the literal initial and terminal
physical islands. -/
theorem actual_seq_of_proper (hSame:PHom
    (fun t:J=>⟨α (toClosed t),hαW t⟩:J→X)
    (fun t:J=>⟨β (toClosed t),hβW t⟩:J→X)):
    Seq (archOn Q G hG W₀) α β:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hSame
  have hFa(t:J):(F (0,t)).val=α (toClosed t):=congrArg Subtype.val (hF0 t)
  have hFb(t:J):(F (1,t)).val=β (toClosed t):=congrArg Subtype.val (hF1 t)
  obtain ⟨j₀,s₀,_,hEq₀⟩:=ring_cover Q G hG hFin I₀ (α 0) hα0 (actual_archOn_sub Q G hG W₀ (hαV 0))
  obtain ⟨j₁,s₁,_,hEq₁⟩:=ring_cover Q G hG hFin I₁ (α 1) hα1 (actual_archOn_sub Q G hG W₀ (hαV 1))
  let L:AllRing Q G:=⟨I₀,j₀⟩
  let R:AllRing Q G:=⟨I₁,j₁⟩
  let CL:=range (rings Q G hG hFin L).c
  let CR:=range (rings Q G hG hFin R).c
  have hLa:α 0∈CL:=⟨s₀,hEq₀.symm⟩
  have hRa:α 1∈CR:=⟨s₁,hEq₁.symm⟩
  have hLband:α 0∈band (rings Q G hG hFin L):=⟨(s₀,0),⟨trivial,by norm_num⟩,hEq₀.symm⟩
  have hRband:α 1∈band (rings Q G hG hFin R):=⟨(s₁,0),⟨trivial,by norm_num⟩,hEq₁.symm⟩
  obtain ⟨v₀,hv₀,hV₀⟩:=closed_near_start hα (band_open _) hLband
  obtain ⟨v₁,hv₁,hV₁⟩:=closed_near_end hα (band_open _) hRband
  have hInit₀:∃r>0,∀t:J,(t:ℝ)<r→F (0,t)∈EE.near (some I₀):=by
    obtain ⟨v,hv,hV⟩:=hBig0
    exact ⟨v,hv,fun t ht=>by rw [hF0];exact hV t ht⟩
  have hInit₁:∃r>0,∀t:J,1-r<(t:ℝ)→F (0,t)∈EE.near (some I₁):=by
    obtain ⟨v,hv,hV⟩:=hBig1
    exact ⟨v,hv,fun t ht=>by rw [hF0];exact hV t ht⟩
  obtain ⟨r₀,hr₀,hR₀⟩:=actual_uniform_low_same_ring Q G hG hFin EE Et hNested hTiny F hF I₀ L hInit₀
    ⟨v₀,hv₀,fun t ht=>(hFa t).symm ▸ hV₀ (toClosed t) ht⟩
  obtain ⟨r₁,hr₁,hR₁⟩:=actual_uniform_high_same_ring Q G hG hFin EE Et hNested hTiny F hF I₁ R hInit₁
    ⟨v₁,hv₁,fun t ht=>(hFa t).symm ▸ hV₁ (toClosed t) ht⟩
  have hB₀:β 0∈support (rings Q G hG hFin L):=
    endpoint_support_start Q G hG hFin L hβ ⟨r₀,hr₀,fun t ht=>hFb t ▸ hR₀ 1 t ht⟩
  have hB₁:β 1∈support (rings Q G hG hFin R):=
    endpoint_support_end Q G hG hFin R hβ ⟨r₁,hr₁,fun t ht=>hFb t ▸ hR₁ 1 t ht⟩
  have hLb:β 0∈CL:=support_boundary_circle Q G hG hFin W₀ L hB₀ (hβV 0) hβ0
  have hRb:β 1∈CR:=support_boundary_circle Q G hG hFin W₀ R hB₁ (hβV 1) hβ1
  let ε:=min 1 (min r₀ r₁)/4
  have hε:0<ε:=div_pos (lt_min one_pos (lt_min hr₀ hr₁)) (by norm_num)
  have hε':ε<1/2:=by dsimp [ε];linarith [min_le_left (1:ℝ) (min r₀ r₁)]
  have hε₀:ε<r₀:=by dsimp [ε];linarith [(min_le_right (1:ℝ) (min r₀ r₁)).trans (min_le_left r₀ r₁)]
  have hε₁:ε<r₁:=by dsimp [ε];linarith [(min_le_right (1:ℝ) (min r₀ r₁)).trans (min_le_right r₀ r₁)]
  let K:=doubleCompress Q G hG hFin L R
  have hKL(s:unitInterval)(x:S)(hx:x∈CL):K (s,x)∈CL:=by
    dsimp only [K]
    rw [double_fixes_circle Q G hG hFin L R L s hx];exact hx
  have hKR(s:unitInterval)(x:S)(hx:x∈CR):K (s,x)∈CR:=by
    dsimp only [K]
    rw [double_fixes_circle Q G hG hFin L R R s hx];exact hx
  have low_a(u:unitInterval)(hu:(u:ℝ)≤ε):K (1,α u)∈CL:=by
    by_cases h0:u=0
    · rw [h0];exact hKL _ _ hLa
    · let t:J:=⟨u.val,unitInterval.pos_iff_ne_zero.2 h0,hu.trans_lt (hε'.trans (by norm_num))⟩
      have he:toClosed t=u:=Subtype.ext rfl
      have hL:α u∈lowBand Q G hG hFin L:=by rw [←he,←hFa];exact hR₀ 0 t (hu.trans_lt hε₀)
      exact double_low_left Q G hG hFin L R hL
  have low_b(u:unitInterval)(hu:(u:ℝ)≤ε):K (1,β u)∈CL:=by
    by_cases h0:u=0
    · rw [h0];exact hKL _ _ hLb
    · let t:J:=⟨u.val,unitInterval.pos_iff_ne_zero.2 h0,hu.trans_lt (hε'.trans (by norm_num))⟩
      have he:toClosed t=u:=Subtype.ext rfl
      have hL:β u∈lowBand Q G hG hFin L:=by rw [←he,←hFb];exact hR₀ 1 t (hu.trans_lt hε₀)
      exact double_low_left Q G hG hFin L R hL
  have high_a(u:unitInterval)(hu:1-ε≤(u:ℝ)):K (1,α u)∈CR:=by
    by_cases h1:u=1
    · rw [h1];exact hKR _ _ hRa
    · let t:J:=⟨u.val,by linarith,unitInterval.lt_one_iff_ne_one.2 h1⟩
      have he:toClosed t=u:=Subtype.ext rfl
      have hR:α u∈lowBand Q G hG hFin R:=by rw [←he,←hFa];apply hR₁;change 1-r₁<(u:ℝ);linarith
      exact double_low_right Q G hG hFin L R hR
  have high_b(u:unitInterval)(hu:1-ε≤(u:ℝ)):K (1,β u)∈CR:=by
    by_cases h1:u=1
    · rw [h1];exact hKR _ _ hRb
    · let t:J:=⟨u.val,by linarith,unitInterval.lt_one_iff_ne_one.2 h1⟩
      have he:toClosed t=u:=Subtype.ext rfl
      have hR:β u∈lowBand Q G hG hFin R:=by rw [←he,←hFb];apply hR₁;change 1-r₁<(u:ℝ);linarith
      exact double_low_right Q G hG hFin L R hR
  let F':unitInterval×J→S:=fun t=>(F t).val
  have hF':Continuous F':=continuous_subtypeVal.comp hF.continuous
  have hFV(z:unitInterval×J):F' z∈(archOn Q G hG W₀).S ∅:=by
    have hz:(F z).val∈thinOn Q G W₀:=hX (F z).property
    rw [actual_thin_on_closed_minus_rings Q G hG hFin W₀] at hz
    exact hz.1
  have hLeft(s:unitInterval):K (1,F' (s,interiorParam hε hε' 0))∈CL:=by
    have h:=hR₀ s (interiorParam hε hε' 0) (by simpa using hε₀)
    exact double_low_left Q G hG hFin L R h
  have hRight(s:unitInterval):K (1,F' (s,interiorParam hε hε' 1))∈CR:=by
    have hu:1-r₁<(interiorParam hε hε' 1:ℝ):=by rw [interior_one];linarith
    exact double_low_right Q G hG hFin L R (hR₁ s _ hu)
  have hRel:=relative_closed_from_middle K (double_cont Q G hG hFin L R)
    (double_zero Q G hG hFin L R) (double_preserves_V Q G hG hFin W₀ hLargeW L R)
    hKL hKR hε hε' hα hβ hαV hβV hLa hRa hLb hRb low_a high_a low_b high_b
    F' hF' hFV hFa hFb hLeft hRight
  refine ⟨I₀,I₁,hRel.mono Subset.rfl ?_ ?_⟩
  · rintro _ ⟨s,rfl⟩;exact ring_on_fine Q G hG hFin I₀ j₀ s
  · rintro _ ⟨s,rfl⟩;exact ring_on_fine Q G hG hFin I₁ j₁ s
end Genuine
end GeneralMultibrot.ActualALSewnClosedFromProper
