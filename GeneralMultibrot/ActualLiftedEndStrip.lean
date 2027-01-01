/- Genuine strip coordinate on a universal covering disk for every
actual annular AF end and every designated physical lift point.
The two covers are compared by uniqueness, not a chosen abstract
deck chart. -/
module
public import GeneralMultibrot.ActualStripGeodesicHull
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2500000

theorem actual_end_disk_cover {Y:Set ℂ}{N:Filter ℂ}{Q:ℂ→ ℂ}{h:ℝ}(A:AF Y N Q h):
    Univ Y (Q ∘ ds h):=by
  have hDs:MapsTo (ds h) (ball 0 1) (S h):=fun _ hz=>ds_mem A.h_pos hz
  have hCs:MapsTo (cs h) (S h) (ball 0 1):=fun _ hz=>cs_mem A.h_pos hz
  refine ⟨A.diff.comp (ds_diff h) hDs,A.maps.comp hDs,?_,?_⟩
  · intro z hz
    have hD:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (ds_diff h)
      (fun x hx y hy H=>by rw [←cs_ds A.h_pos hx,←cs_ds A.h_pos hy,H]) hz
    have hQ:=A.deriv_ne (ds h z) (hDs hz)
    have hSo:IsOpen (S h):=(isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
    have hC:=((A.diff.differentiableAt (hSo.mem_nhds (hDs hz))).hasDerivAt).comp z
      ((ds_diff h).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [hC.deriv]
    exact mul_ne_zero hQ hD
  · intro f hf hm a ha b hb he
    obtain ⟨L,hLd,hLm,hLQ,hL0⟩:=A.lift (ball 0 1) isOpen_ball (convex_ball (0:ℂ) 1)
      f hf hm a ha (ds h b) (hDs hb) he
    let M:=cs h ∘ L
    refine ⟨M,(cs_diff A.h_pos).comp hLd hLm,hCs.comp hLm,?_,?_⟩
    · intro z hz
      change Q (ds h (cs h (L z)))=f z
      rw [ds_cs A.h_pos (hLm hz),hLQ z hz]
    · change cs h (L a)=b
      rw [hL0,cs_ds A.h_pos hb]

structure ActualLiftedEnd (P Q:ℂ→ ℂ)(h:ℝ) where
  T:ℂ→ ℂ
  T':ℂ→ ℂ
  diff:DifferentiableOn ℂ T (ball 0 1)
  maps:MapsTo T (ball 0 1) (S h)
  diff':DifferentiableOn ℂ T' (S h)
  maps':MapsTo T' (S h) (ball 0 1)
  left:∀z∈ball (0:ℂ) 1,T' (T z)=z
  right:∀z∈S h,T (T' z)=z
  proj:∀z∈ball (0:ℂ) 1,Q (T z)=P z

theorem actual_lifted_end_chart {Y:Set ℂ}{N:Filter ℂ}{P Q:ℂ→ ℂ}{h:ℝ}
    (hP:Univ Y P)(A:AF Y N Q h){z w:ℂ}(hz:z∈ball (0:ℂ) 1)(hw:w∈S h)(hEq:P z=Q w):
    ∃L:ActualLiftedEnd P Q h,L.T z=w∧L.T' w=z:=by
  let R:=Q ∘ ds h
  have hR:=actual_end_disk_cover A
  let u:=cs h w
  have hu:u∈ball (0:ℂ) 1:=cs_mem A.h_pos hw
  have hRu:R u=P z:=by change Q (ds h (cs h w))=P z;rw [ds_cs A.h_pos hw,hEq]
  obtain ⟨L,hLd,hLm,hLP,hL0⟩:=hP.lift R hR.diff hR.maps u hu z hz hRu.symm
  obtain ⟨M,hMd,hMm,hMR,hM0⟩:=hR.lift P hP.diff hP.maps z hz u hu hRu
  have hMR' :∀x∈ball (0:ℂ) 1,R (M x)=P x:=hMR
  have hML:EqOn (fun x=>M (L x)) id (ball (0:ℂ) 1):=
    hR.lift_unique (F:=fun x=>M (L x)) (G:=id) (hMd.comp hLd hLm) differentiableOn_id
      (hMm.comp hLm) (fun x hx=>by rw [hMR _ (hLm hx),hLP _ hx]<;> rfl) hu (by simp [hL0,hM0])
  have hLM:EqOn (fun x=>L (M x)) id (ball (0:ℂ) 1):=
    hP.lift_unique (F:=fun x=>L (M x)) (G:=id) (hLd.comp hMd hMm) differentiableOn_id
      (hLm.comp hMm) (fun x hx=>by rw [hLP _ (hMm hx),hMR' _ hx]<;> rfl) hz (by simp [hL0,hM0])
  have hDs:MapsTo (ds h) (ball 0 1) (S h):=fun _ hz=>ds_mem A.h_pos hz
  have hCs:MapsTo (cs h) (S h) (ball 0 1):=fun _ hz=>cs_mem A.h_pos hz
  let T:=ds h ∘ M
  let T':=L ∘ cs h
  let E:ActualLiftedEnd P Q h:=
    ⟨T,T',(ds_diff h).comp hMd hMm,hDs.comp hMm,(hLd.comp (cs_diff A.h_pos) hCs),
      hLm.comp hCs,fun x hx=>by change L (cs h (ds h (M x)))=x;rw [cs_ds A.h_pos (hMm hx)];exact hLM hx,
      fun x hx=>by change ds h (M (L (cs h x)))=x;rw [show M (L (cs h x))=cs h x from hML (hCs hx)];exact ds_cs A.h_pos hx,
      fun x hx=>hMR x hx⟩
  exact ⟨E,by change ds h (M z)=w;rw [hM0];exact ds_cs A.h_pos hw,hL0⟩

theorem actual_lifted_end_upper_side_convex {P Q:ℂ→ ℂ}{h:ℝ}(hh:0<h)
    (T:ActualLiftedEnd P Q h){a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)
    (hA:T.T a∉S (h/2))(hB:T.T b∉S (h/2)):
    ∀t∈Icc (0:ℝ) 1,T.T (mob a ((t:ℂ)*mob (-a) b))∉S (h/2):=
  actual_strip_upper_side_geodesic hh T.diff T.maps T.diff' T.maps' T.left T.right ha hb hA hB

end GeneralMultibrot.ActualCircleEnergySeparation
