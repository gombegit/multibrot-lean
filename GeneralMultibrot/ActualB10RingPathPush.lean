/- Exact low-ring move, in the bush's OWN normalized filled disk.
The point is moved by clipping a genuine annular lift, independently
of the lift's integer deck choice. No other disk or cap is substituted. -/
module
public import GeneralMultibrot.ActualB10StripBridge
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2000000
local notation "𝔻"=>ball (0:ℂ) 1

def Lower (X:Set ℂ)(E:ℂ→ℂ)(s:ℝ):Set ℂ:=X∪E '' S s

structure Ecv (X Ω:Set ℂ)(p:ℂ→ℂ)(R:RingCoordinates 𝔻 X):Prop where
  univ:Univ Ω p
  opn:IsOpen Ω
  sub:Ω⊆𝔻
  co:𝔻\X⊆Ω

lemma Lower.mono {X:Set ℂ}{E:ℂ→ℂ}{s t:ℝ}(hst:s≤t):
    Lower X E s⊆Lower X E t:=union_subset_union_right _ (image_mono (S_mono hst))

lemma dn_S {s H:ℝ}(hs:0<s){z:ℂ}(hz:z∈S H):dn s z∈S H:=
  ⟨by rw[dn_im];exact lt_min hz.1 hs,by rw[dn_im];exact (min_le_left _ _).trans_lt hz.2⟩

lemma Ecv.rl {X Ω:Set ℂ}{p:ℂ→ℂ}{R:RingCoordinates 𝔻 X}(V:Ecv X Ω p R)
    {z₀ u:ℂ}(hz:z₀∈S R.h)(hu:‖u‖<1)(he:p u=R.P z₀):
    ∃ l:ℂ→ℂ,DifferentiableOn ℂ l (S R.h)∧MapsTo l (S R.h) 𝔻∧
      (∀z∈S R.h,p (l z)=R.P z)∧l z₀=u:=by
  have hh:=R.chart.af.h_pos
  obtain ⟨F,f1,f2,f3,f4⟩:=V.univ.lift (R.P∘ds R.h)
    (R.chart.af.diff.comp (ds_diff _) (fun z hz=>ds_mem hh hz))
    (fun z hz=>V.co (R.chart.af.maps (ds_mem hh hz))) (cs R.h z₀) (cs_mem hh hz) u
    (mem_ball1.2 hu) (by change p u=R.P (ds R.h (cs R.h z₀));rw[ds_cs hh hz,he])
  refine ⟨F∘cs R.h,f1.comp (cs_diff hh) (fun z hz=>cs_mem hh hz),
    f2.comp (fun z hz=>cs_mem hh hz),fun z hz=>?_,f4⟩
  change p (F (cs R.h z))=R.P z
  exact (f3 _ (cs_mem hh hz)).trans (congrArg R.P (ds_cs hh hz))

def Mv (X:Set ℂ)(p E:ℂ→ℂ)(H s:ℝ)(x x':ℂ):Prop:=
  (p x∈Lower X E s∧x'=x)∨∃l:ℂ→ℂ,DifferentiableOn ℂ l (S H)∧MapsTo l (S H) 𝔻∧
    (∀z∈S H,p (l z)=E z)∧∃w∈S H,l w=x∧x'=l (dn s w)

lemma Ecv.mv_ex {X Ω:Set ℂ}{p:ℂ→ℂ}{R:RingCoordinates 𝔻 X}(V:Ecv X Ω p R)
    (s:ℝ){x:ℂ}(hx:‖x‖<1):∃x',Mv X p R.P R.h s x x':=by
  by_cases h:p x∈Lower X R.P s
  · exact ⟨x,Or.inl ⟨h,rfl⟩⟩
  · obtain ⟨z,hz,he⟩:=R.chart.af.surj (p x)
      ⟨V.sub (V.univ.maps (mem_ball1.2 hx)),fun hn=>h (Or.inl hn)⟩
    obtain ⟨l,hld,hlm,hle,hlz⟩:=V.rl hz hx he.symm
    exact ⟨_,Or.inr ⟨l,hld,hlm,hle,z,hz,hlz,rfl⟩⟩

lemma Ecv.mv_uq {X Ω:Set ℂ}{p:ℂ→ℂ}{R:RingCoordinates 𝔻 X}(V:Ecv X Ω p R)
    {s:ℝ}(hs:0<s)(hsH:s≤R.h){x x' w:ℂ}
    (h:Mv X p R.P R.h s x x'){l:ℂ→ℂ}(l1:DifferentiableOn ℂ l (S R.h))
    (l2:MapsTo l (S R.h) 𝔻)(l3:∀z∈S R.h,p (l z)=R.P z)(hw:w∈S R.h)(e:l w=x):
    x'=l (dn s w):=by
  rcases h with ⟨h1,rfl⟩|⟨l',a1,a2,a3,w',hw',e',rfl⟩
  · rw[←e,l3 w hw] at h1
    rcases h1 with h1|⟨z,hz,hzE⟩
    · exact False.elim ((R.chart.af.maps hw).2 h1)
    · obtain ⟨n,hn⟩:=R.fibers z (S_mono hsH hz) w hw hzE
      have hi:w.im≤s:=by rw[hn];simpa using hz.2.le
      rw[dn_id hi,e]
  · have he:R.P w=R.P w':=by rw[←l3 w hw,e,←e',a3 w' hw']
    obtain ⟨n,hn⟩:=R.fibers w hw w' hw' he
    have H:=lift_eq (q:=p) (convex_S R.h).isPreconnected
      (a1.continuousOn.comp (f:=fun z=>z+(n:ℂ)) (by fun_prop) (fun z hz=>add_mem hz n))
      l1.continuousOn
      (fun z hz=>V.univ.inj_near (mem_ball1.1 (a2 (add_mem hz n))))
      (fun z hz=>by change p (l' (z+(n:ℂ)))=p (l z);rw[a3 _ (add_mem hz n),l3 z hz,R.chart.af.per hz n])
      hw (show l' (w+(n:ℂ))=l w by rw[←hn,e',e])
    rw[←H _ (dn_S hs hw),hn,dn_add]
    rfl

lemma Ecv.mv_low_fixed {X Ω:Set ℂ}{p:ℂ→ℂ}{R:RingCoordinates 𝔻 X}(V:Ecv X Ω p R)
    {s:ℝ}(hs:0<s)(hsH:s≤R.h){x x':ℂ}(h:Mv X p R.P R.h s x x')(hp:p x∈Lower X R.P s):
    x'=x:=by
  rcases h with ⟨_,he⟩|⟨l,l1,l2,l3,w,hw,rfl,rfl⟩
  · exact he
  · exact (V.mv_uq hs hsH (Or.inl ⟨hp,rfl⟩) l1 l2 l3 hw rfl).symm

end GeneralMultibrot.ActualB10BoundedPathClass
