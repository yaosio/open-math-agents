"""Run a local research worker, respecting the shared supervisor stop flag.
A termination or timeout prints UNKNOWN, not UNSAT.
"""
import pathlib,sys,subprocess,time,signal,os
out=sys.argv[1];seconds=int(sys.argv[2]);args=sys.argv[3:]
env=os.environ.copy();env['PYTHONPATH']='/tmp/cw-sat'
start=time.monotonic()
with open(out,'w',buffering=1)as f:
    if pathlib.Path('lease-stop.flag').exists():print('Not started: lease STOP',file=f);sys.exit(1)
    p=subprocess.Popen(args,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    try:
        while p.poll() is None:
            if time.monotonic()-start>=seconds or pathlib.Path('lease-stop.flag').exists():
                os.killpg(p.pid,signal.SIGTERM);p.wait();print('UNKNOWN: stopped or wall-time cap',file=f,flush=True);break
            time.sleep(1)
    except KeyboardInterrupt:
        print('UNKNOWN: interrupted for a different research approach',file=f,flush=True)
    finally:
        if p.poll() is None:os.killpg(p.pid,signal.SIGTERM);p.wait()
    print('Exit',p.returncode,'elapsed',time.monotonic()-start,file=f,flush=True)
