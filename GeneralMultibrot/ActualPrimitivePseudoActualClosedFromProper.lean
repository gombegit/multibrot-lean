/- Source-only integration. Proper interior homotopies need not
extend to either endpoint: actual compact positive-height gates,
uniform proper avoidance and connected slices keep the two ends
in their literal selected rings. The existing finite restriction
and compression core then gives the required compact Seq. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveRingCompression GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper
set_option maxHeartbeats 3500000
set_option Elab.async false
def closeParam (t:J):unitInterval:=⟨t.val,t.property.1.le,t.property.2.le⟩
section Near
variable {S:Type}[TopologicalSpace S]{a:unitInterval→S}(ha:Continuous a)
variable {O:Set S}(hO:IsOpen O)
include ha hO in
theorem closed_near_start (h0:a 0∈O):
    ∃r>0,∀t:unitInterval,(t:ℝ)<r→a t∈O:=by
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (ha.continuousAt.eventually_mem (hO.mem_nhds h0))
  refine ⟨r,hr,fun t ht=>hR ?_⟩
  change dist (t:ℝ) 0<r
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
include ha hO in
theorem closed_near_end (h1:a 1∈O):
    ∃r>0,∀t:unitInterval,1-r<(t:ℝ)→a t∈O:=by
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (ha.continuousAt.eventually_mem (hO.mem_nhds h1))
  refine ⟨r,hr,fun t ht=>hR ?_⟩
  change dist (t:ℝ) 1<r
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 t.property.2)]
  linarith
end Near

variable {S:Type}[TopologicalSpace S][T2Space S]

def slab (C:GeneralMultibrot.RouteOrder.Ring S)(a b:ℝ):Set S:=C.E '' (Icc (0:ℝ) 1×ˢ Icc a b)
theorem slab_compact (C:GeneralMultibrot.RouteOrder.Ring S){a b:ℝ}(ha:-1<a)(hb:b<1):IsCompact (slab C a b):=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (C.cont.mono (fun z hz=>⟨trivial,⟨ha.trans_le hz.2.1,hz.2.2.trans_lt hb⟩⟩))
theorem slab_mem (C:GeneralMultibrot.RouteOrder.Ring S)(s r:ℝ){a b:ℝ}(ha:-1<a)(hb:b<1)(hr:r∈Icc a b):
    C.E (s,r)∈slab C a b:=by
  refine ⟨(Int.fract s,r),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hr⟩,?_⟩
  have he : C.E (Int.fract s + (⌊s⌋ : ℤ),r) = C.E (Int.fract s,r) := per_int C _ _ ⟨ha.trans_le hr.1,hr.2.trans_lt hb⟩ _
  rw [Int.fract_add_floor] at he
  exact he.symm
def low (C:GeneralMultibrot.RouteOrder.Ring S):Set S:=C.E '' (univ×ˢ Ioo (0:ℝ) (1/4))
theorem low_open (C:GeneralMultibrot.RouteOrder.Ring S):IsOpen (low C):=
  C.opn _ (fun z hz=>⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩) (isOpen_univ.prod isOpen_Ioo)
theorem low_sub (C:GeneralMultibrot.RouteOrder.Ring S):low C⊆band C:=by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩,rfl⟩
theorem low_closure (C:GeneralMultibrot.RouteOrder.Ring S):closure (low C)⊆slab C 0 (1/4):=by
  apply closure_minimal _ (slab_compact C (by norm_num) (by norm_num)).isClosed
  rintro _ ⟨z,hz,rfl⟩
  exact slab_mem C z.1 z.2 (by norm_num) (by norm_num) ⟨hz.2.1.le,hz.2.2.le⟩
section ProperGate
variable {ι:Type}{A:Arch S ι}(B:Rim A)
abbrev AllRing:=Σ i:ι,B.Cir i
def rings (ii:AllRing B):GeneralMultibrot.RouteOrder.Ring S:=B.ring ii.1 ii.2
variable {X:Set S}
variable (hNo:∀x∈X,∀ii:ι,x∉A.isle ii)
variable (hPos:∀ii:AllRing B,∀s r:ℝ,0 < r → r < 1 →(rings B ii).E (s,r)∈X)
variable (hX:X⊆A.S ∅)

def gate (ii:AllRing B):Set S:=slab (rings B ii) (1/4) (1/4)
include hPos in
theorem gate_subset (ii:AllRing B):gate B ii⊆X:=by
  rintro _ ⟨⟨s,r⟩,hz,rfl⟩
  have he:r=1/4:=le_antisymm hz.2.2 hz.2.1
  subst r
  exact hPos ii s _ (by norm_num) (by norm_num)

include hNo in
theorem low_closure_outside (ii:AllRing B){x:S}(hx:x∈X)
    (h:x∈closure (low (rings B ii))) (hg:x∉gate B ii):
    x∈low (rings B ii):=by
  obtain ⟨⟨s,r⟩,hz,rfl⟩:=low_closure (rings B ii) h
  have h0:0<r:=by
    refine lt_of_le_of_ne hz.2.1 ?_
    intro he
    exact hNo _ hx ii.1 (by simpa [rings,GeneralMultibrot.RouteOrder.Ring.c,←he] using B.sub ii.1 ii.2 s)
  have h1:r<1/4:=by
    refine lt_of_le_of_ne hz.2.2 ?_
    intro he
    exact hg ⟨(s,r),⟨hz.1,⟨he.ge,he.le⟩⟩,rfl⟩
  exact ⟨(s,r),⟨trivial,⟨h0,h1⟩⟩,rfl⟩

include hNo hX in
theorem initial_low (ii:AllRing B){a:unitInterval→S}(ha:Continuous a)
    (haX:∀t:J,a (closeParam t)∈X)(h0:a 0∈range (rings B ii).c):
    ∃r>0,∀t:J,(t:ℝ)<r→a (closeParam t)∈low (rings B ii):=by
  let U:=(rings B ii).E '' (univ×ˢ Ioo (-(1/4):ℝ) (1/4))
  have hU:IsOpen U:=(rings B ii).opn _ (fun z hz=>⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩)
    (isOpen_univ.prod isOpen_Ioo)
  have h0':a 0∈U:=by
    obtain ⟨s,hs⟩:=h0;exact ⟨(s,0),⟨trivial,by norm_num⟩,hs⟩
  obtain ⟨r,hr,hR⟩:=closed_near_start ha hU h0'
  refine ⟨r,hr,fun t ht=>?_⟩
  obtain ⟨⟨s,v⟩,hz,hz'⟩:=hR (closeParam t) ht
  have hN:0≤v:=(B.side ii.1 ii.2 ∅ (by simp) s v
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩).1 (hz'.symm ▸ hX (haX t))
  have hP:0<v:=lt_of_le_of_ne hN (fun he=>hNo _ (haX t) ii.1
    (by rw[←hz',←he];exact B.sub ii.1 ii.2 s))
  exact ⟨(s,v),⟨trivial,hP,hz.2.2⟩,hz'⟩

include hNo hX in
theorem terminal_low (ii:AllRing B){a:unitInterval→S}(ha:Continuous a)
    (haX:∀t:J,a (closeParam t)∈X)(h1:a 1∈range (rings B ii).c):
    ∃r>0,∀t:J,1-r<(t:ℝ)→a (closeParam t)∈low (rings B ii):=by
  let b:unitInterval→S:=fun t=>a ⟨1-(t:ℝ),sub_nonneg.2 t.property.2,sub_le_self _ t.property.1⟩
  have hb:Continuous b:=ha.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)
  have hB(t:J):b (closeParam t)=a (closeParam (rev t)):=rfl
  obtain ⟨r,hr,hR⟩:=initial_low B hNo hX ii hb (fun t=>by rw[hB];exact haX (rev t)) (by simpa[b] using h1)
  refine ⟨r,hr,fun t ht=>?_⟩
  have h:=hR (rev t) (by change 1-(t:ℝ)<r;linarith)
  rw[hB,rev_rev] at h
  exact h

include hNo hPos in
theorem actual_uniform_low_gate (ii:AllRing B){F:unitInterval×J→X}
    (hF:IsProperMap F)
    (hInit:∃r>0,∀t:J,(t:ℝ)<r→(F (0,t)).val∈low (rings B ii)):
    ∃r>0,∀s:unitInterval,∀t:J,(t:ℝ)<r→(F (s,t)).val∈low (rings B ii):=by
  let K:Set X:=Subtype.val ⁻¹' gate B ii
  have hK:IsCompact K:=by
    rw[Subtype.isCompact_iff]
    have he:Subtype.val '' K=gate B ii:=by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩;exact hz
      · intro hx;exact ⟨⟨x,gate_subset B hPos ii hx⟩,hx,rfl⟩
    rw[he]
    exact slab_compact _ (by norm_num) (by norm_num)
  obtain ⟨e,he,hE⟩:=proper_avoids_core hF hK
  obtain ⟨r,hr,hR⟩:=hInit
  refine ⟨min e r,lt_min he hr,fun s t ht=>?_⟩
  let v:unitInterval→S:=fun u=>(F (u,t)).val
  have hv:Continuous v:=continuous_subtype_val.comp (hF.continuous.comp (continuous_id.prodMk continuous_const))
  have hCov:range v⊆low (rings B ii)∪(closure (low (rings B ii)))ᶜ:=by
    rintro _ ⟨u,rfl⟩
    by_cases hc:v u∈closure (low (rings B ii))
    · exact Or.inl (low_closure_outside B hNo ii (F (u,t)).property hc
        (hE u t (Or.inl (ht.trans_le (min_le_left _ _)))))
    · exact Or.inr hc
  have hDis:Disjoint (low (rings B ii)) (closure (low (rings B ii)))ᶜ:=
    disjoint_left.2 (fun _ ha hb=>hb (subset_closure ha))
  exact (isPreconnected_range hv).subset_left_of_subset_union (low_open _) isClosed_closure.isOpen_compl
    hDis hCov ⟨v 0,mem_range_self 0,hR t (ht.trans_le (min_le_right _ _))⟩ (mem_range_self s)

include hNo hPos in
theorem actual_uniform_high_gate (ii:AllRing B){F:unitInterval×J→X}
    (hF:IsProperMap F)
    (hInit:∃r>0,∀t:J,1-r<(t:ℝ)→(F (0,t)).val∈low (rings B ii)):
    ∃r>0,∀s:unitInterval,∀t:J,1-r<(t:ℝ)→(F (s,t)).val∈low (rings B ii):=by
  let T:unitInterval×J≃ₜunitInterval×J:=(Homeomorph.refl _).prodCongr revH
  obtain ⟨a,ha,hA⟩:=hInit
  obtain ⟨r,hr,hR⟩:=actual_uniform_low_gate B hNo hPos ii (F:=F∘T) (hF.comp T.isProperMap)
    ⟨a,ha,fun t ht=>hA (rev t) (by change 1-a<1-(t:ℝ);linarith)⟩
  refine ⟨r,hr,fun s t ht=>?_⟩
  have he:=hR s (rev t) (by change 1-(t:ℝ)<r;linarith)
  change (F (s,rev (rev t))).val∈_ at he
  rwa[rev_rev] at he

include hPos in
theorem slab_boundary (ii:AllRing B){x:S}(hx:x∈slab (rings B ii) 0 (1/4))(hOut:x∉X):
    x∈range (rings B ii).c:=by
  obtain ⟨⟨s,r⟩,hz,rfl⟩:=hx
  have he:r=0:=by
    by_contra hn
    exact hOut (hPos ii s r (lt_of_le_of_ne hz.2.1 (Ne.symm hn))
      (hz.2.2.trans_lt (by norm_num)))
  exact ⟨s,by rw[show (rings B ii).c s=(rings B ii).E (s,0) from rfl,←he]⟩
theorem endpoint_slab_start (ii:AllRing B){α:unitInterval→S}(hα:Continuous α)
    (hL:∃r>0,∀u:J,(u:ℝ)<r→α (closeParam u)∈low (rings B ii)):
    α 0∈slab (rings B ii) 0 (1/4):=by
  by_contra h
  obtain ⟨r,hr,hR⟩:=closed_near_start hα (slab_compact (a:=0) (b:=1/4) (rings B ii) (by norm_num) (by norm_num)).isClosed.isOpen_compl h
  obtain ⟨v,hv,hV⟩:=hL
  let u:J:=⟨min 1 (min r v)/2,half_pos (lt_min one_pos (lt_min hr hv)),by linarith [min_le_left (1:ℝ) (min r v)]⟩
  have hu:(u:ℝ)<r:=by change min 1 (min r v)/2<r;linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_left r v)]
  have hu':(u:ℝ)<v:=by change min 1 (min r v)/2<v;linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_right r v)]
  exact hR (closeParam u) hu ((fun h=>low_closure (rings B ii) (subset_closure h)) (hV u hu'))

theorem endpoint_slab_end (ii:AllRing B){α:unitInterval→S}(hα:Continuous α)
    (hL:∃r>0,∀u:J,1-r<(u:ℝ)→α (closeParam u)∈low (rings B ii)):
    α 1∈slab (rings B ii) 0 (1/4):=by
  by_contra h
  obtain ⟨r,hr,hR⟩:=closed_near_end hα (slab_compact (a:=0) (b:=1/4) (rings B ii) (by norm_num) (by norm_num)).isClosed.isOpen_compl h
  obtain ⟨v,hv,hV⟩:=hL
  let e:=min 1 (min r v)/2
  have hE:0<e:=half_pos (lt_min one_pos (lt_min hr hv))
  have hE1:e<1:=by dsimp [e];linarith [min_le_left (1:ℝ) (min r v)]
  let u:J:=⟨1-e,sub_pos.2 hE1,sub_lt_self _ hE⟩
  have hu:1-r<(u:ℝ):=by change 1-r<1-e;dsimp [e];linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_left r v)]
  have hu':1-v<(u:ℝ):=by change 1-v<1-e;dsimp [e];linarith [(min_le_right (1:ℝ) (min r v)).trans (min_le_right r v)]
  exact hR (closeParam u) hu ((fun h=>low_closure (rings B ii) (subset_closure h)) (hV u hu'))


def doubleCompress (ii J:AllRing B)(z:unitInterval×S):S:=
  compress (rings B J) z.1 (compress (rings B ii) z.1 z.2)
theorem double_cont (ii J:AllRing B):Continuous (doubleCompress B ii J):=
  (compress_continuous _).comp (continuous_fst.prodMk (compress_continuous _))
theorem double_zero (ii J:AllRing B)(x:S):doubleCompress B ii J (0,x)=x:=by simp [doubleCompress,compress_zero]
theorem double_preserves_V (ii J:AllRing B)(s:unitInterval)(x:S)(hx:x∈A.S ∅):
    doubleCompress B ii J (s,x)∈A.S ∅:=
  compress_preserves_side _ (B.side J.1 J.2 ∅ (by simp)) s
    (compress_preserves_side _ (B.side ii.1 ii.2 ∅ (by simp)) s hx)

variable (hDis:∀ii J:AllRing B,ii≠J→Disjoint (band (rings B ii)) (band (rings B J)))
include hDis in
theorem compress_other_circle (ii J:AllRing B)(s:unitInterval){x:S}(hx:x∈range (rings B J).c):
    compress (rings B ii) s x=x:=by
  by_cases he:ii=J
  · subst ii;exact compress_circle_fixed _ s hx
  · have hb:x∈band (rings B J):=by obtain ⟨a,rfl⟩:=hx;exact ⟨(a,0),⟨trivial,by norm_num⟩,rfl⟩
    exact compress_off_support _ _ _ (fun h=>disjoint_left.1 (hDis ii J he) (support_sub _ h) hb)

include hDis in
theorem double_fixes_circle (ii J L:AllRing B)(s:unitInterval){x:S}(hx:x∈range (rings B L).c):
    doubleCompress B ii J (s,x)=x:=by
  unfold doubleCompress
  rw [compress_other_circle B hDis ii L s hx,compress_other_circle B hDis J L s hx]

include hDis in
theorem double_low_left (ii J:AllRing B){x:S}(hx:x∈low (rings B ii)):
    doubleCompress B ii J (1,x)∈range (rings B ii).c:=by
  obtain ⟨⟨a,r⟩,hr,rfl⟩:=hx
  have h:=compress_low_to_circle (rings B ii) a r hr.2.1.le hr.2.2.le
  unfold doubleCompress
  rw [compress_other_circle B hDis J ii _ h]
  exact h

include hDis in
theorem double_low_right (ii J:AllRing B){x:S}(hx:x∈low (rings B J)):
    doubleCompress B ii J (1,x)∈range (rings B J).c:=by
  by_cases he:ii=J
  · subst ii;exact double_low_left B hDis J J hx
  · have hb:x∈band (rings B J):=low_sub (rings B J) hx
    unfold doubleCompress
    rw [compress_off_support _ _ _ (fun h=>disjoint_left.1 (hDis ii J he) (support_sub _ h) hb)]
    obtain ⟨⟨a,r⟩,hr,rfl⟩:=hx
    exact compress_low_to_circle _ a r hr.2.1.le hr.2.2.le


section ClosedCuts
variable {α β:unitInterval→S}
variable (hα:Continuous α)(hβ:Continuous β)
variable (hαV:∀t,α t∈A.S ∅)(hβV:∀t,β t∈A.S ∅)
variable (hαW:∀t:J,α (closeParam t)∈X)(hβW:∀t:J,β (closeParam t)∈X)
variable (I₀ I₁:ι)
variable (hα0:α 0∈A.isle I₀)(hα1:α 1∈A.isle I₁)
variable (hβ0:β 0∉X)(hβ1:β 1∉X)
include hNo hPos hX hDis hα hβ hαV hβV hα0 hα1 hβ0 hβ1 in
/-- Exact compact Seq required in Pas.cls_eq, without an endpoint
extension of the proper homotopy. -/
theorem actual_seq_of_proper (hSame:PHom
    (fun t:J=>⟨α (closeParam t),hαW t⟩:J→X)
    (fun t:J=>⟨β (closeParam t),hβW t⟩:J→X)):
    Seq A α β:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hSame
  have hFa(t:J):(F (0,t)).val=α (closeParam t):=congrArg Subtype.val (hF0 t)
  have hFb(t:J):(F (1,t)).val=β (closeParam t):=congrArg Subtype.val (hF1 t)
  obtain ⟨j₀,s₀,_,hEq₀⟩:=B.cover I₀ (α 0) hα0 (hαV 0)
  obtain ⟨j₁,s₁,_,hEq₁⟩:=B.cover I₁ (α 1) hα1 (hαV 1)
  let L:AllRing B:=⟨I₀,j₀⟩
  let R:AllRing B:=⟨I₁,j₁⟩
  let CL:=range (rings B L).c
  let CR:=range (rings B R).c
  have hLa:α 0∈CL:=⟨s₀,hEq₀.symm⟩
  have hRa:α 1∈CR:=⟨s₁,hEq₁.symm⟩
  obtain ⟨v₀,hv₀,hV₀⟩:=initial_low B hNo hX L hα hαW hLa
  obtain ⟨v₁,hv₁,hV₁⟩:=terminal_low B hNo hX R hα hαW hRa
  obtain ⟨r₀,hr₀,hR₀⟩:=actual_uniform_low_gate B hNo hPos L hF
    ⟨v₀,hv₀,fun t ht=>(hFa t).symm ▸ hV₀ t ht⟩
  obtain ⟨r₁,hr₁,hR₁⟩:=actual_uniform_high_gate B hNo hPos R hF
    ⟨v₁,hv₁,fun t ht=>(hFa t).symm ▸ hV₁ t ht⟩
  have hB₀:β 0∈slab (rings B L) 0 (1/4):=
    endpoint_slab_start B L hβ ⟨r₀,hr₀,fun t ht=>hFb t ▸ hR₀ 1 t ht⟩
  have hB₁:β 1∈slab (rings B R) 0 (1/4):=
    endpoint_slab_end B R hβ ⟨r₁,hr₁,fun t ht=>hFb t ▸ hR₁ 1 t ht⟩
  have hLb:β 0∈CL:=slab_boundary B hPos L hB₀ hβ0
  have hRb:β 1∈CR:=slab_boundary B hPos R hB₁ hβ1
  let ε:=min 1 (min r₀ r₁)/4
  have hε:0<ε:=div_pos (lt_min one_pos (lt_min hr₀ hr₁)) (by norm_num)
  have hε':ε<1/2:=by dsimp [ε];linarith [min_le_left (1:ℝ) (min r₀ r₁)]
  have hε₀:ε<r₀:=by dsimp [ε];linarith [(min_le_right (1:ℝ) (min r₀ r₁)).trans (min_le_left r₀ r₁)]
  have hε₁:ε<r₁:=by dsimp [ε];linarith [(min_le_right (1:ℝ) (min r₀ r₁)).trans (min_le_right r₀ r₁)]
  let K:=doubleCompress B L R
  have hKL(s:unitInterval)(x:S)(hx:x∈CL):K (s,x)∈CL:=by
    dsimp only [K]; rw [double_fixes_circle B hDis L R L s hx];exact hx
  have hKR(s:unitInterval)(x:S)(hx:x∈CR):K (s,x)∈CR:=by
    dsimp only [K]; rw [double_fixes_circle B hDis L R R s hx];exact hx
  have low_a(u:unitInterval)(hu:(u:ℝ)≤ε):K (1,α u)∈CL:=by
    by_cases h0:u=0
    · rw [h0];exact hKL _ _ hLa
    · let t:J:=⟨u.val,unitInterval.pos_iff_ne_zero.2 h0,hu.trans_lt (hε'.trans (by norm_num))⟩
      have he:closeParam t=u:=Subtype.ext rfl
      have hL:α u∈low (rings B L):=by rw [←he,←hFa];exact hR₀ 0 t (hu.trans_lt hε₀)
      exact double_low_left B hDis L R hL
  have low_b(u:unitInterval)(hu:(u:ℝ)≤ε):K (1,β u)∈CL:=by
    by_cases h0:u=0
    · rw [h0];exact hKL _ _ hLb
    · let t:J:=⟨u.val,unitInterval.pos_iff_ne_zero.2 h0,hu.trans_lt (hε'.trans (by norm_num))⟩
      have he:closeParam t=u:=Subtype.ext rfl
      have hL:β u∈low (rings B L):=by rw [←he,←hFb];exact hR₀ 1 t (hu.trans_lt hε₀)
      exact double_low_left B hDis L R hL
  have high_a(u:unitInterval)(hu:1-ε≤(u:ℝ)):K (1,α u)∈CR:=by
    by_cases h1:u=1
    · rw [h1];exact hKR _ _ hRa
    · let t:J:=⟨u.val,by linarith,unitInterval.lt_one_iff_ne_one.2 h1⟩
      have he:closeParam t=u:=Subtype.ext rfl
      have hR:α u∈low (rings B R):=by rw [←he,←hFa];apply hR₁;change 1-r₁<(u:ℝ);linarith
      exact double_low_right B hDis L R hR
  have high_b(u:unitInterval)(hu:1-ε≤(u:ℝ)):K (1,β u)∈CR:=by
    by_cases h1:u=1
    · rw [h1];exact hKR _ _ hRb
    · let t:J:=⟨u.val,by linarith,unitInterval.lt_one_iff_ne_one.2 h1⟩
      have he:closeParam t=u:=Subtype.ext rfl
      have hR:β u∈low (rings B R):=by rw [←he,←hFb];apply hR₁;change 1-r₁<(u:ℝ);linarith
      exact double_low_right B hDis L R hR
  let F':unitInterval×J→S:=fun t=>(F t).val
  have hF':Continuous F':=continuous_subtype_val.comp hF.continuous
  have hFV(z:unitInterval×J):F' z∈A.S ∅:=hX (F z).property
  have hLeft(s:unitInterval):K (1,F' (s,interiorParam hε hε' 0))∈CL:=by
    have h:=hR₀ s (interiorParam hε hε' 0) (by simpa using hε₀)
    exact double_low_left B hDis L R h
  have hRight(s:unitInterval):K (1,F' (s,interiorParam hε hε' 1))∈CR:=by
    have hu:1-r₁<(interiorParam hε hε' 1:ℝ):=by rw [interior_one];linarith
    exact double_low_right B hDis L R (hR₁ s _ hu)
  have hRel:=relative_closed_from_middle K (double_cont B L R)
    (double_zero B L R) (double_preserves_V B L R)
    hKL hKR hε hε' hα hβ hαV hβV hLa hRa hLb hRb low_a high_a low_b high_b
    F' hF' hFV hFa hFb hLeft hRight
  refine ⟨I₀,I₁,hRel.mono Subset.rfl ?_ ?_⟩
  · rintro _ ⟨s,rfl⟩;exact B.sub I₀ j₀ s
  · rintro _ ⟨s,rfl⟩;exact B.sub I₁ j₁ s
end ClosedCuts
end ProperGate

section ActualBands
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePseudoActualArch
open GeneralMultibrot.ActualPrimitivePseudoActualRim
open GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
variable {ι Y:Type}[TopologicalSpace Y][LocallyPathConnectedSpace Y]
variable {G:S→Y}(hG:IsCoveringMap G)
variable (D B:ι→Set Y)(P:Atlas D B)(hFiber:∀y:Y,(G⁻¹'{y}).Finite)
def window (i:ι):Set Y:=P.pr i '' {z:Strip (P.R i)|P.t i-P.δ i<z.val.im∧z.val.im<P.t i+P.δ i}
theorem window_open (i:ι):IsOpen (window D B P i):=
  P.opened i _ ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).inter
    (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const))
theorem band_in_window (ii:Island (G:=G) D)(j:Circle D B P ii):
    band (ring hG D B P hFiber ii j)⊆G⁻¹'window D B P ii.1:=by
  rintro _ ⟨⟨s,r⟩,hr,rfl⟩
  obtain ⟨_,z,hz,hPr⟩:=ring_point hG D B P hFiber ii j s r hr.2
  refine ⟨z,⟨?_,?_⟩,hPr.symm⟩
  · rw[hz];nlinarith [mul_lt_mul_of_pos_left hr.2.1 (P.dp ii.1)]
  · rw[hz];nlinarith [mul_lt_mul_of_pos_left hr.2.2 (P.dp ii.1)]

/-- The chosen finite-cover ring is relatively closed in the lift
of its exact physical target window. A compact angle/height slab
around any putative limit suffices; no extension to the ends of
the strip is invoked. This also works with the existing weaker
ring_exists witnesses, without changing their actual chosen rings. -/
theorem actual_band_relative_closed (ii:Island (G:=G) D)(j:Circle D B P ii)
    {x:S}(hx:x∈closure (band (ring hG D B P hFiber ii j)))
    (hxW:G x∈window D B P ii.1):
    x∈band (ring hG D B P hFiber ii j):=by
  let C:=ring hG D B P hFiber ii j
  obtain ⟨z,hz,hze⟩:=hxW
  let e:=min (z.val.im-(P.t ii.1-P.δ ii.1)) (P.t ii.1+P.δ ii.1-z.val.im)/2
  have he:0<e:=half_pos (lt_min (sub_pos.2 hz.1) (sub_pos.2 hz.2))
  let a:ℝ:=(z.val.im-e-P.t ii.1)/P.δ ii.1
  let b:ℝ:=(z.val.im+e-P.t ii.1)/P.δ ii.1
  have ha:-1<a:=by
    dsimp[a];apply (lt_div_iff₀ (P.dp ii.1)).2
    dsimp[e];linarith [hz.1, hz.2, min_le_left (z.val.im-(P.t ii.1-P.δ ii.1)) (P.t ii.1+P.δ ii.1-z.val.im)]
  have hb:b<1:=by
    dsimp[b];apply (div_lt_iff₀ (P.dp ii.1)).2
    dsimp[e];linarith [hz.1, hz.2, min_le_right (z.val.im-(P.t ii.1-P.δ ii.1)) (P.t ii.1+P.δ ii.1-z.val.im)]
  let V:=G⁻¹'(P.pr ii.1 '' {w:Strip (P.R ii.1)|z.val.im-e<w.val.im∧w.val.im<z.val.im+e})
  have hV:IsOpen V:=(P.opened ii.1 _
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const))).preimage hG.continuous
  have hxV:x∈V:=⟨z,⟨by linarith,by linarith⟩,hze⟩
  have hSl:band C∩V⊆slab C a b:=by
    rintro _ ⟨⟨⟨s,r⟩,hr,rfl⟩,hw⟩
    obtain ⟨w,hw,hwe⟩:=hw
    obtain ⟨_,v,hv,hve⟩:=ring_point hG D B P hFiber ii j s r hr.2
    obtain ⟨n,hn⟩:=P.exactFiber ii.1 v w (hve.symm.trans hwe.symm)
    have him:w.val.im=v.val.im:=by simpa [shift] using congrArg (fun q:Strip (P.R ii.1)=>q.val.im) hn
    have h1:a≤r:=by dsimp[a];apply (div_le_iff₀ (P.dp ii.1)).2;linarith [hw.1,him,hv]
    have h2:r≤b:=by dsimp[b];apply (le_div_iff₀ (P.dp ii.1)).2;linarith [hw.2,him,hv]
    exact slab_mem C s r ha hb ⟨h1,h2⟩
  have hxCl:x∈closure (band C∩V):=by
    apply mem_closure_iff_nhds.2
    intro N hN
    obtain ⟨y,hy,hyN⟩:=mem_closure_iff_nhds.1 hx (N∩V) (inter_mem hN (hV.mem_nhds hxV))
    exact ⟨y,hy.1,⟨hyN,hy.2⟩⟩
  obtain ⟨u,hu,rfl⟩:=(closure_minimal hSl (slab_compact C ha hb).isClosed) hxCl
  exact ⟨u,⟨trivial,⟨ha.trans_le hu.2.1,hu.2.2.trans_lt hb⟩⟩,rfl⟩

variable (hSmall:∀i,IsOpen (D i))(hLarge:∀i,IsOpen (B i))
variable (hCl:∀i,closure (D i)⊆B i)
variable (hReflect:∀i u v,G u∈D i→G v∈D i→v∈connectedComponentIn (G⁻¹'B i) u→v∈connectedComponentIn (G⁻¹'D i) u)
variable (hDisj:Pairwise (Disjoint on B))(hFin:Finite (Island (G:=G) D))
include hG hFiber hSmall hLarge hCl hReflect hDisj hFin in
/-- Two different literal upper Rim labels give disjoint actual
bands. Distinct physical enlarged components are disjoint; within
one component, relative closedness and connectedness imply that an
overlap would force their real zero contours to coincide. -/
theorem actual_bands_disjoint
    (i j:AllRing (rim hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber))
    (hne:i≠j):Disjoint
      (band (rings (rim hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber) i))
      (band (rings (rim hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber) j)):=by
  let A₀:=arch hG D B hSmall hLarge hCl hReflect hDisj hFin
  let R₀:=rim hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber
  rcases i with ⟨ii,i⟩
  rcases j with ⟨J,j⟩
  change Disjoint (band (ring hG D B P hFiber ii i)) (band (ring hG D B P hFiber J j))
  apply disjoint_left.2
  intro x hx hy
  have hI:x∈bigIsland D B ii:=by
    obtain ⟨⟨s,r⟩,hr,rfl⟩:=hx
    exact (ring_point hG D B P hFiber ii i s r hr.2).1
  have hJ:x∈bigIsland D B J:=by
    obtain ⟨⟨s,r⟩,hr,rfl⟩:=hy
    exact (ring_point hG D B P hFiber J j s r hr.2).1
  have he:ii=J:=actual_big_isl_disj D B hCl hReflect hDisj ii J hI hJ
  subst J
  let C:=ring hG D B P hFiber ii i
  let C':=ring hG D B P hFiber ii j
  have hConn:IsPreconnected (band C'):=(isPreconnected_univ.prod isPreconnected_Ioo).image C'.E C'.cont
  have hSub:band C'⊆band C∪(closure (band C))ᶜ:=by
    intro y hy
    by_cases hc:y∈closure (band C)
    · exact Or.inl (actual_band_relative_closed hG D B P hFiber ii i hc
        (band_in_window hG D B P hFiber ii j hy))
    · exact Or.inr hc
  have hNest:=hConn.subset_left_of_subset_union (band_open C) isClosed_closure.isOpen_compl
    (disjoint_left.2 (fun y ha hb=>hb (subset_closure ha))) hSub ⟨x,hy,hx⟩
  have hC:C'.c 0∈band C:=hNest ⟨(0,0),⟨trivial,by norm_num⟩,rfl⟩
  obtain ⟨⟨s,r⟩,hr,her⟩:=hC
  obtain ⟨_,z,hz,hZe⟩:=ring_point hG D B P hFiber ii i s r hr.2
  obtain ⟨_,w,hw,hWe⟩:=ring_point hG D B P hFiber ii j 0 0 (by norm_num)
  have hEq:P.pr ii.1 z=P.pr ii.1 w:=hZe.symm.trans ((congrArg G her).trans hWe)
  obtain ⟨n,hn⟩:=P.exactFiber ii.1 z w hEq
  have him:w.val.im=z.val.im:=by simpa[shift] using congrArg (fun q:Strip (P.R ii.1)=>q.val.im) hn
  have hr0:r=0:=by nlinarith [hz,hw,P.dp ii.1,him]
  have hCeq:C.c s=C'.c 0:=by simpa [GeneralMultibrot.RouteOrder.Ring.c,hr0] using her
  have hij:i=j:=R₀.uniq ii i j s 0 hCeq
  subst j
  exact hne rfl
end ActualBands

section Frame
set_option quotPrecheck false
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameChart
open GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualRim
open GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas
open GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandRank
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
open Complex
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
variable (O:Outer M)(hd:2≤d){K:Fin p→Set ℂ}(A:PhysicalHoles O.U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=O.U) (K:=K) P h)
variable (r R:Fin p→ℝ)(hr:∀i,0<r i∧r i<R i)(hR:∀i,R i<L.k (some i))
variable (hK:∀i:ZMod p,M.K i=K (phase i))
variable (hB:∀i:ZMod p,M.B i=fill (K:=K) (P:=P) (phase i) (r (phase i)))
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (phase i):ℂ)*Complex.I)) '' Icc 0 1)
variable (a:Option (Fin p)→ℝ)(ha:∀i:Fin p,a (some i)=r i)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "B₀"=>fun i:ZMod p=>large (τ:=τ) O (K:=K) (P:=P) i (R (phase i))
local notation "D₀"=>C (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀" => ↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "J₀"=>Island (G:=g₀) D₀
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]
variable (W:FrameData O hd u)
local notation "A₀"=>actualArch O hd A H L Ex r R hr hR hK hB hFr u W
local notation "B₁"=>actualRim O hd A H L Ex r R hr hR hK hB hFr u W
local notation "P₀"=>GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas.atlas (τ:=τ) O H L r R hr hR hK hB hFr
local notation "T₀"=>(g₀ ⁻¹'(Subtype.val ⁻¹' trimmed H L a):Set S₀)

/-- The actual positive-height same-ring collar, including its
quarter-height gate, lies in the TRUE trimmed target (all other
end cuts are avoided as well by their disjoint canonical low
charts). -/
theorem actual_positive_canonical_collar (i:Fin p)(z:ℂ)(hz:z∈GeneralMultibrot.CanonicalQuadCore.S (L.k (some i)))
    (hCut:a (some i)<z.im):P (some i) z∈trimmed H L a:=by
  have hzY: P (some i) z∈physicalDomain O.U K:=(H.af _).maps
    (S_mono ((L.half _).trans (half_le_self (H.pos _).le)) hz)
  refine ⟨hzY,?_⟩
  intro e w hw hwe
  let y:physicalDomain O.U K:=⟨P (some i) z,hzY⟩
  have hy:y∈GeneralMultibrot.PrimitiveActualLowSystem.O H L (some i):=⟨z,hz,rfl⟩
  have hy':y∈GeneralMultibrot.PrimitiveActualLowSystem.O H L e:=⟨w,hw,hwe⟩
  have he:some i=e:=by
    by_contra hn
    exact disjoint_left.1 (Odisj H L hn) hy hy'
  subst e
  obtain ⟨n,hn⟩:=L.fibers _ z hz w hw hwe.symm
  have him:w.im=z.im:=by simpa using congrArg Complex.im hn
  rwa[him]

/- Genuine actual small marked closures (not only interiors) are
avoided by any point in the actual thin regular surface. -/
include r R hr hR hK hB hFr ha in
theorem actual_trimmed_avoids_fine (i:ZMod p)(z:X₀)
    (hz:(z:ℂ)∈trimmed H L a):z∉closure (D₀ i):=by
  intro hCl
  by_cases hs:z∈D₀ i
  · change (z:ℂ)∈M.B i at hs
    rw[hB i] at hs
    rcases hs with hs|⟨w,hw,hwe⟩
    · exact hz.1.2 (mem_iUnion.2 ⟨phase i,hs⟩)
    · have hg:=hz.2 (some (phase i)) w (S_mono ((hr _).2.le.trans (hR _).le) hw) hwe
      rw[ha] at hg
      exact (not_lt_of_ge hw.2.le) hg
  · obtain ⟨s,he⟩:=((P₀).boundary i z).1 ⟨hCl,hs⟩
    let v:=linePoint ((P₀).tp i) ((P₀).tr i) s
    have hV:v.val∈S (L.k (some (phase i))):=S_mono (hR _).le v.property
    have hEq:P (some (phase i)) v.val=(z:ℂ):=(congrArg Subtype.val he).symm
    have hg:=hz.2 (some (phase i)) v.val hV hEq
    rw[ha] at hg
    exact lt_irrefl _ hg

/- Actual named same-frame hypotheses for the proper-to-closed
adapter. The proper domain is literally g⁻¹(trimmed H L a), with
the same physical a and all fine closures. No new ring chosen. -/
include ha in
theorem actual_frame_gate_data:
    (∀x∈T₀,∀ii:J₀,x∉(A₀).isle ii)∧
    (∀ii:AllRing B₁,∀s v:ℝ,0 < v → v < 1 →(rings B₁ ii).E (s,v)∈T₀)∧
    T₀⊆(A₀).S ∅∧
    (∀ii J:AllRing B₁,ii≠J→Disjoint (band (rings B₁ ii)) (band (rings B₁ J))):=by
  have hLarge:=mark_big_open (τ:=τ) O A H L Ex r R hr hR
  have hCl:=mark_closure (τ:=τ) O r R hr hB hFr
  have hRef:=mark_big_reflect O hd A H L Ex r R hr hR hK hB u W
  have hDis:=mark_big_disjoint (τ:=τ) O A H L R hR
  have hFin:=islands_fin (τ:=τ) O hd u
  have hNo:∀x∈T₀,∀ii:J₀,x∉(A₀).isle ii:=by
    intro x hx ii hI
    change x∈closure ii.2.val at hI
    rw[actual_isle_closed_relation W.projCover D₀ B₀ ii hLarge hCl hRef] at hI
    exact actual_trimmed_avoids_fine (τ:=τ) O H L r R hr hR hK hB hFr a ha ii.1 (g₀ x) hx hI.2
  have hPos:∀ii:AllRing B₁,∀s v:ℝ,0 < v → v < 1 →(rings B₁ ii).E (s,v)∈T₀:=by
    rintro ⟨ii,j⟩ s v hv hv'
    obtain ⟨_,z,hz,hPr⟩:=ring_point W.projCover D₀ B₀ P₀ W.frameFin ii j s v
      ⟨by linarith,hv'⟩
    change (((g₀ ((rings B₁ ⟨ii,j⟩).E (s,v))):X₀):ℂ)∈trimmed H L a
    have hPr' : g₀ ((rings B₁ ⟨ii,j⟩).E (s,v)) = (P₀).pr ii.1 z := hPr
    rw[hPr']
    apply actual_positive_canonical_collar O H L a (phase ii.1) z.val
      (S_mono (hR _).le z.property)
    rw[ha,hz]
    have hp:=(P₀).dp ii.1
    change r (phase ii.1)<r (phase ii.1)+(P₀).δ ii.1*v
    exact lt_add_of_pos_right _ (mul_pos hp hv)
  refine ⟨hNo,hPos,?_,?_⟩
  · intro x hx
    exact (A₀).mem_S.2 ⟨trivial,fun ii _ hi=>hNo x hx ii ((A₀).sub ii hi)⟩
  · exact fun ii J hne=>actual_bands_disjoint W.projCover D₀ B₀ P₀ W.frameFin
      (Copen O) hLarge hCl hRef hDis hFin ii J hne

/- The actual same-frame compact cut comparison ready for the
two-positive-hit Pas.cls_eq case. It does not classify an outer
terminal none as a marked island. All cut continuity, true open
thin-interior avoidance, and genuine proper-class equality are
literal caller facts. -/
include ha in
theorem actual_frame_seq_of_proper
    (α β:unitInterval→S₀)
    (hα:Continuous α)(hβ:Continuous β)
    (hαV:∀t,α t∈(A₀).S ∅)(hβV:∀t,β t∈(A₀).S ∅)
    (hαW:∀t:J,α (closeParam t)∈T₀)(hβW:∀t:J,β (closeParam t)∈T₀)
    (I₀ I₁:J₀)(hα0:α 0∈(A₀).isle I₀)(hα1:α 1∈(A₀).isle I₁)
    (hβ0:β 0∉T₀)(hβ1:β 1∉T₀)
    (hSame:PHom (fun t:J=>⟨α (closeParam t),hαW t⟩:J→T₀)
      (fun t:J=>⟨β (closeParam t),hβW t⟩:J→T₀)):
    Seq A₀ α β:=by
  obtain ⟨hNo,hPos,hX,hDis⟩:=actual_frame_gate_data O hd A H L Ex r R hr hR hK hB hFr a ha u W
  exact actual_seq_of_proper B₁ hNo hPos hX hDis hα hβ hαV hβV hαW hβW I₀ I₁ hα0 hα1 hβ0 hβ1 hSame
end Frame
end GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper
