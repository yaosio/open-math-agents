"""Heartbeat for actual ongoing local research. Never print a lease secret.
Stop all guarded workers if desk STOPs or lease becomes unavailable.
No submission or note automation. Root periodically checks live workers."""
import urllib.request,urllib.parse,urllib.error,json,time,sys
from pathlib import Path
x=json.loads(Path('planning-lease.private.json').read_text());lease=x['lease']
r=Path('causal-note-receipt.json');last=json.loads(r.read_text()).get('id',3112890)if r.exists()else 3112890
while not Path('lease-stop.flag').exists():
 try:
  u='https://lefttosolve.com/api/desk/beat?'+urllib.parse.urlencode({'lease':lease,'since':last})
  with urllib.request.urlopen(urllib.request.Request(u,method='POST',data=b''),timeout=25)as response:
   data=json.loads(response.read());last=data.get('last_note',data.get('lastNote',last))
   Path('heartbeat-public.json').write_text(json.dumps({'utc':time.strftime('%FT%TZ',time.gmtime()),'status':response.status,'last_note':last}))
   print('HEARTBEAT',response.status,time.strftime('%FT%TZ',time.gmtime()),last,flush=True)
   Path('latest-notes.json').write_text(json.dumps(data.get('notes',[])))
   if response.status!=200 or data.get('stop') or data.get('status')in ('settled','stop','STOP'):
    Path('lease-stop.flag').write_text('Desk stopped or refused lease\n');break
 except Exception as e:
  print('HEARTBEAT ERROR',getattr(e,'code',type(e).__name__),flush=True);Path('lease-stop.flag').write_text('Heartbeat failure; no active lease assumed\n');break
 time.sleep(390)
